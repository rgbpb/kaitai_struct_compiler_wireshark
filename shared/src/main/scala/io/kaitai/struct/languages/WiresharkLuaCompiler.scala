package io.kaitai.struct.languages

import io.kaitai.struct.{ClassTypeProvider, RuntimeConfig, Utils}
import io.kaitai.struct.datatype.{DataType, FixedEndian, InheritedEndian, KSError, ValidationNotEqualError, LittleEndian, BigEndian}
import io.kaitai.struct.datatype.DataType._
import io.kaitai.struct.exprlang.Ast
import io.kaitai.struct.format._
import io.kaitai.struct.languages.components._
import io.kaitai.struct.translators.LuaTranslator

class WiresharkLuaCompiler(typeProvider: ClassTypeProvider, config: RuntimeConfig)
  extends LuaCompiler(typeProvider, config) {

  import WiresharkLuaCompiler._

  def protoName: String = "proto"

  override def fileHeader(topClassName: String): Unit = {
    outHeader.puts(s"-- $headerComment")
    outHeader.puts("--")
    outHeader.puts("-- This file is compatible with Lua 5.3")
    outHeader.puts

    importList.add("local _ks_lua_version = tonumber(_VERSION:match(\"^Lua (%d+%.%d+)\"))")
    importList.add("if not _ks_lua_version or _ks_lua_version < 5.3 then")
    importList.add("    error(\"Kaitai Struct Wireshark dissectors require Lua 5.3 or newer; found \" .. _VERSION .. \". Use a Wireshark build compiled with Lua 5.3 or newer.\")")
    importList.add("end")
    importList.add("local class = require(\"class\")")
    importList.add("require(\"tvbstream\")")
    importList.add("require(\"kaitaistruct\")")

    val className = type2class(topClassName)
    importList.add(s"local $protoName = Proto('$topClassName', '$className')")
    importList.add(s"$protoName.fields = {}")
    // All ProtoFields live in this one table (see registerProtoField), instead of
    // one Lua `local` each: a function may only have ~200 locals / 255 upvalues,
    // which a large spec would exceed.
    importList.add(s"local $fieldsTable = {}")
    // one entry: ImportList drops duplicate lines, such as repeated `end`s
    if (usesObjectAliases)
      importList.add(treeHelpers.mkString("\n"))
    out.puts
    // Keeps class names private to this file: several dissectors may bundle
    // the same import, and all Wireshark scripts share one Lua state.
    out.puts("local _ENV = setmetatable({}, {__index = _G})")
    out.puts
    out.puts(s"function ${protoName}.dissector(tvb, pinfo, root)")
    out.inc
    out.puts(s"pinfo.cols.protocol = '$className'")
    val rootItem = s"root:add($protoName, tvb(), '$className')"
    out.puts(s"local tree = ${if (usesObjectAliases) s"ks_tree($rootItem)" else rootItem}")
    out.puts(s"local io = $kstreamName(TVBStream(tvb))")
    out.puts(s"local obj = $className(io, tree)")
    out.dec
    out.puts("end")
    out.puts("")
  }

  // All types reachable from `start` (inclusive) by following `next`.
  private def reachableTypes(start: List[ClassSpec], next: ClassSpec => Iterable[ClassSpec]): List[ClassSpec] = {
    val seen = scala.collection.mutable.LinkedHashMap[List[String], ClassSpec]()
    def visit(cs: ClassSpec): Unit =
      if (!seen.contains(cs.name)) {
        seen(cs.name) = cs
        next(cs).foreach(visit)
      }
    start.foreach(visit)
    seen.values.toList
  }

  // Types that parsing an object of type `cs` can create objects of.
  private def parsedTypes(cs: ClassSpec): List[ClassSpec] = {
    def userTypes(dataType: DataType): List[ClassSpec] = dataType match {
      case ut: UserType => ut.classSpec.toList
      case st: SwitchType => st.cases.values.toList.flatMap(userTypes)
      case _ => Nil
    }
    val parsed = cs.seq.map(_.dataType) ++
      cs.instances.values.collect { case p: ParseInstanceSpec => p.dataType }
    parsed.flatMap(userTypes)
  }

  // User types, and types only known to be some struct.
  private def isObjectType(dataType: DataType): Boolean = dataType match {
    case _: StructType => true
    case _ => false
  }

  // Types whose values can be of several kinds, decided at run time.
  private def isDynamicType(dataType: DataType): Boolean = dataType match {
    case _: SwitchType | AnyType => true
    case _ => false
  }

  private def leafTypes(dataType: DataType): List[DataType] = dataType match {
    case st: SwitchType => st.cases.values.toList.flatMap(leafTypes)
    case at: ArrayType => leafTypes(at.elType)
    case t => List(t)
  }

  // The types that the value of `expr`, evaluated in `cs`, can have. A `switch-on`
  // with incompatible cases makes the compiler type such an expression as just
  // `AnyType`, so look the cases up in the attribute it refers to. For an array,
  // these are the types of its elements. None if they can't be told.
  private def possibleTypes(cs: ClassSpec, expr: Ast.expr, seen: Set[(List[String], String)] = Set()): Option[List[DataType]] = {
    def all(exprs: Seq[Ast.expr]): Option[List[DataType]] = {
      val types = exprs.map(possibleTypes(cs, _, seen))
      if (types.forall(_.isDefined)) Some(types.flatMap(_.get).toList) else None
    }

    def member(owner: ClassSpec, name: String): Option[List[DataType]] = {
      val attr = owner.seq.find(_.id == NamedIdentifier(name)).map(_.dataType)
        .orElse(owner.params.find(_.id == NamedIdentifier(name)).map(_.dataType))
      val types = attr.map(leafTypes).orElse(
        owner.instances.get(InstanceIdentifier(name)).flatMap {
          case p: ParseInstanceSpec => Some(leafTypes(p.dataType))
          case v: ValueInstanceSpec =>
            val key = (owner.name, name)
            v.dataTypeOpt match {
              case Some(t) if !leafTypes(t).contains(AnyType) => Some(leafTypes(t))
              case _ if seen.contains(key) => None
              case _ => possibleTypes(owner, v.value, seen + key)
            }
        }
      )
      types.filterNot(_.contains(AnyType))
    }

    expr match {
      case Ast.expr.Name(id) => member(cs, id.name)
      case Ast.expr.Attribute(obj, id) =>
        val owners: Option[List[ClassSpec]] = obj match {
          case Ast.expr.Name(Ast.identifier("_root")) => Some(List(typeProvider.topClass))
          case _ => possibleTypes(cs, obj, seen).map(_.collect { case ut: UserType => ut.classSpec }.flatten)
        }
        owners.flatMap { os =>
          val types = os.map(member(_, id.name))
          if (types.nonEmpty && types.forall(_.isDefined)) Some(types.flatMap(_.get)) else None
        }
      case Ast.expr.Subscript(array, _) => possibleTypes(cs, array, seen)
      case Ast.expr.IfExp(_, ifTrue, ifFalse) => all(Seq(ifTrue, ifFalse))
      case Ast.expr.List(elements) => all(elements)
      case _ => None
    }
  }

  // Whether a value instance of this type, or an element of it, can be an object.
  private def mayBeObject(cs: ClassSpec, expr: Ast.expr, dataType: DataType): Boolean = dataType match {
    case at: ArrayType => mayBeObject(cs, expr, at.elType)
    case st: SwitchType => leafTypes(st).exists(isObjectType)
    case AnyType => possibleTypes(cs, expr).forall(_.exists(isObjectType))
    case t => isObjectType(t)
  }

  // Array elements that can be shown. Nested arrays can't.
  private def isShownElement(elType: DataType): Boolean = elType match {
    case _: NumericType | _: BooleanType | _: StrType | _: BytesType | _: EnumType => true
    case t => isObjectType(t) || isDynamicType(t)
  }

  // Parameter names must not collide with `io`, `tree`, `parent` and `root`,
  // the other arguments of the generated constructors.
  override def paramName(id: Identifier): String = s"p_${idToStr(id)}"

  // Whether any type of this dissector, nested and imported ones included, has a
  // value instance or parameter referring to an object. Only then is the tree
  // recorded.
  private lazy val usesObjectAliases: Boolean =
    reachableTypes(typeProvider.allClasses.values.toList, cs => cs.types.values ++ parsedTypes(cs)).exists { cs =>
      cs.instances.values.exists {
        case vi: ValueInstanceSpec => vi.dataTypeOpt.exists(mayBeObject(cs, vi.value, _))
        case _ => false
      } || cs.params.exists { p =>
        p.dataType match {
          case at: ArrayType => isObjectType(at.elType)
          case t => isObjectType(t)
        }
      }
    }

  // Whether the type being compiled can, directly or indirectly, contain itself
  // and therefore needs the guard against endless recursion. Types with
  // parameters are excluded: the same type at the same position may parse
  // differently there.
  private def needsRecursionGuard: Boolean = {
    val cs = typeProvider.nowClass
    cs.params.isEmpty && reachableTypes(parsedTypes(cs), parsedTypes).exists(_.name == cs.name)
  }

  // Lua helpers emitted at the top of dissectors that have object aliases.
  //
  // wslua can't enumerate the children of a TreeItem, so `ks_tree` wraps one and
  // records what is added to it. `mirror` replays that record elsewhere, which
  // shows an already parsed object a second time without reading it again.
  //
  // `ks_is_enclosing` tells whether `obj` is `node` or one of its parents:
  // mirroring such an object would copy a tree into itself.
  private val treeHelpers: List[String] = List(
    "local function ks_tree(item)",
    "    local node = {item = item, calls = {}}",
    "    function node:add(...)",
    "        local child = ks_tree(self.item:add(...))",
    "        self.calls[#self.calls + 1] = {args = table.pack(...), child = child}",
    "        return child",
    "    end",
    "    function node:set_len(len)",
    "        self.len = len",
    "        self.item:set_len(len)",
    "    end",
    "    function node:set_generated()",
    "        self.generated = true",
    "        self.item:set_generated()",
    "    end",
    "    function node:mirror(source)",
    "        for _, call in ipairs(source.calls) do",
    "            local child = self:add(table.unpack(call.args, 1, call.args.n))",
    "            if call.child.len then child:set_len(call.child.len) end",
    "            if call.child.generated then child:set_generated() end",
    "            child:mirror(call.child)",
    "        end",
    "    end",
    "    return node",
    "end",
    "local function ks_is_enclosing(obj, node)",
    "    if rawequal(obj, node._root) then return true end",
    "    while node do",
    "        if rawequal(obj, node) then return true end",
    "        node = node._parent",
    "    end",
    "    return false",
    "end"
  )

  // Reads `-x-wireshark:` from the root type's `meta:` block (see MetaSpec.raw)
  // and emits the DissectorTable registration(s) it describes, e.g.:
  //   -x-wireshark:
  //     table: ethertype
  //     pattern: 0x22f0
  // or, for multiple registrations:
  //   -x-wireshark:
  //     - table: ethertype
  //       pattern: 0x22f0
  //     - table: udp.port
  //       pattern: 11159
  // typeProvider.topClass (not nowClass, which by this point in codegen no
  // longer points at the root type) is the root ClassSpec, and .meta is a
  // plain field on it - no further unwrapping needed. A CLI table/pattern pair
  // replaces all registrations from the root type's metadata.
  override def fileFooter(topClassName: String): Unit = {
    emitProtoFieldDeclarations()
    // The only global of this file: dissectors that use this spec as an opaque
    // type refer to its root class by name.
    out.puts(s"_G.${type2class(topClassName)} = ${type2class(topClassName)}")
    (config.wiresharkTable, config.wiresharkPattern) match {
      case (Some(table), Some(pattern)) =>
        emitDissectorTableRegistration(table, pattern.toString)
      case (None, None) =>
        typeProvider.topClass.meta.raw.get("-x-wireshark") match {
          case Some(regs: List[_]) => regs.foreach(emitWiresharkRegistration)
          case Some(reg: Map[_, _]) => emitWiresharkRegistration(reg)
          case Some(_) | None => // absent, or a shape we don't recognize - nothing to register
        }
      case _ =>
        throw new IllegalArgumentException("--wireshark-table and --wireshark-pattern must be specified together")
    }
  }

  private def emitWiresharkRegistration(regAny: Any): Unit = {
    val reg = regAny match {
      case m: Map[_, _] => m.asInstanceOf[Map[String, Any]]
      case _ => return
    }
    val tableOpt = reg.get("table").collect { case s: String => s }
    val patternOpt = reg.get("pattern")
    (tableOpt, patternOpt) match {
      case (Some(table), Some(pattern)) =>
        val patternLua = pattern match {
          case s: String => s"'$s'"
          case n => n.toString
        }
        emitDissectorTableRegistration(table, patternLua)
      case _ =>
        // malformed entry (missing table/pattern) - ignore rather than fail the build
    }
  }

  private def emitDissectorTableRegistration(table: String, patternLua: String): Unit = {
    val varName = s"dt_${table.replaceAll("[^a-zA-Z0-9_]", "_")}"
    val escapedTable = table.flatMap {
      case '\\' => "\\\\"
      case '\'' => "\\'"
      case '\n' => "\\n"
      case '\r' => "\\r"
      case '\t' => "\\t"
      case c if c < ' ' || c == '\u007f' => f"\\${c.toInt}%03d"
      case c => c.toString
    }
    out.puts(s"local $varName = DissectorTable.get('$escapedTable')")
    out.puts(s"$varName:add($patternLua, $protoName)")
  }

  override def classConstructorHeader(name: List[String], parentType: DataType, rootClassName: List[String], isHybrid: Boolean, params: List[ParamDefSpec]): Unit = {
    val endianAdd = if (isHybrid) ", is_le" else ""
    val paramsList = Utils.join(params.map((p) => paramName(p.id)), "", ", ", ", ")

    out.puts(s"function ${types2class(name)}:_init($paramsList" + s"io, tree, parent, root$endianAdd)")
    out.inc
    out.puts(s"$kstructName._init(self, io)")
    out.puts("self._parent = parent")
    out.puts("self._root = root or self")
    out.puts("self._tree = tree")
    // An object that starts where one of its parents of the same type started
    // would parse exactly the same thing again, forever.
    if (needsRecursionGuard) {
      val typeName = types2class(name)
      out.puts(s"self._ks_type = '$typeName'")
      out.puts("self._ks_start = io:pos()")
      out.puts("local _p = parent")
      out.puts("while _p do")
      out.inc
      out.puts("if _p._ks_type == self._ks_type and _p._io == io and _p._ks_start == self._ks_start then")
      out.inc
      out.puts("self._ks_repeated = true")
      out.dec
      out.puts("end")
      out.puts("_p = _p._parent")
      out.dec
      out.puts("end")
    }
    if (isHybrid)
      out.puts("self._is_le = is_le")

    // Store parameters passed to us
    params.foreach((p) => handleAssignmentSimple(p.id, paramName(p.id)))
  }

  // Maps a Kaitai DataType onto a Wireshark ftypes.* constant. Width-aware
  // (a `b11` field is a UINT16, not a blanket BYTES/UINT32), and unwraps
  // EnumType down to its underlying int type: for an attribute with `enum:`
  // set, dataType *is* EnumType(name, basedOn) - see AttrSpec/DataType.fromYaml
  // - so without unwrapping it here, every enum field fell through to the
  // catch-all "BYTES" case below.
  def attr2wireshark(attrType: DataType): String =
    attrType match {
      case _:BytesLimitType => "BYTES"
      case Int1Type(false) => "UINT8"
      case Int1Type(true) => "INT8"
      case IntMultiType(signed, width, _) =>
        // width was previously ignored here, so every multi-byte int (u2/u4/u8...)
        // was mis-reported as a 32-bit field regardless of its real size.
        val prefix = if (signed) "INT" else "UINT"
        s"$prefix${width.width * 8}"
      case BitsType1(_) | CalcBooleanType => "BOOLEAN"
      // Types of value instances (computed, not read from the stream).
      // Enum-typed ones get 32 bits so Wireshark's valuestring lookup works
      // (it doesn't apply to 64-bit fields); plain computed ints use 64 bits.
      case EnumType(_, _, CalcIntType) => "INT32"
      case CalcIntType => "INT64"
      case CalcFloatType => "DOUBLE"
      case CalcStrType => "STRING"
      case CalcBytesType => "BYTES"
      case BitsType(width, _) =>
        // bucket by bit width into the smallest ftype that holds it, instead of
        // always falling back to BYTES (which made tree:add reject a plain number).
        if (width <= 8) "UINT8"
        else if (width <= 16) "UINT16"
        else if (width <= 32) "UINT32"
        else "UINT64"
      case FloatMultiType(width, _) =>
        if (width.width == 8) "DOUBLE" else "FLOAT"
      // Always FT_STRING, never FT_STRINGZ: Kaitai strings are delimited by a size
      // or a terminator that is not necessarily NUL, and the tree item gets an explicit
      // range + decoded value. For FT_STRINGZ Wireshark searches the packet for a NUL byte
      // starting at the item offset; if there is none before the end of the data it
      // raises "TreeItem_add: out of bounds" (e.g. terminator: 0x7c in term_strz).
      case _:StrType => "STRING"
      case EnumType(_, _, basedOn) => attr2wireshark(basedOn)
      case _ => "BYTES"
    }

  // Lua numbers can't carry full 64-bit precision when passed to single-arg
  // Int64()/UInt64(), which convert through IEEE 754 double (53-bit mantissa)
  // and turn INT64_MAX (9223372036854775807) into 2^63 -> INT64_MIN.
  // Round-trip through the raw 8-byte representation instead.
  private def wrap64(spec: String, valueSrc: String): String = spec match {
    case "UINT64" => s"UInt64.decode(string.pack('<i8', $valueSrc), true)"
    case "INT64" => s"Int64.decode(string.pack('<i8', $valueSrc), true)"
    case _ => valueSrc
  }

  // Name of the Lua table holding every ProtoField of the generated dissector.
  def fieldsTable: String = "pf"

  // ProtoField declarations collected while the parser code is generated:
  // table key -> arguments of ProtoField.new(...), in first-use order. They are
  // printed once, by fileFooter. The generated _read() code only refers to them
  // as `pf.<key>` at run time, so it doesn't matter that they are declared after it.
  private val protoFieldDecls = scala.collection.mutable.LinkedHashMap[String, String]()

  // Registers a field and returns the Lua expression referring to it. Asking for
  // the same field again (e.g. a repeated attribute is visited twice) returns the
  // same entry; a different field that maps to an already used key gets a numeric
  // suffix instead of silently replacing the first one.
  private def registerProtoField(baseKey: String, args: String): String = {
    var key = baseKey
    var n = 1
    while (protoFieldDecls.get(key).exists(_ != args)) {
      n += 1
      key = s"${baseKey}_$n"
    }
    protoFieldDecls.getOrElseUpdate(key, args)
    s"$fieldsTable.$key"
  }

  private def emitProtoFieldDeclarations(): Unit =
    protoFieldDecls.foreach { case (key, args) =>
      out.puts(s"$fieldsTable.$key = ProtoField.new($args)")
      out.puts(s"table.insert($protoName.fields, $fieldsTable.$key)")
    }

  // Builds the arguments of ProtoField.new(...), including the valuestring
  // table (raw id -> symbolic name) for enum-typed fields.
  private def protoFieldArgs(shortName: String, dotName: String, spec: String, attrType: DataType): String = {
    val enumSpecOpt = attrType match {
      case et: EnumType => et.enumSpec
      case _ => None
    }
    enumSpecOpt match {
      case Some(es) =>
        val entries = es.map.iterator.map { case (id, v) =>
          val keyLua = if (id == BigInt(Long.MinValue)) "(-9223372036854775807 - 1)" else id.toString
          s"[$keyLua] = '${v.name}'"
        }.mkString(", ")
        s"'$shortName', '$dotName', ftypes.$spec, {$entries}, base.DEC"
      case None =>
        s"'$shortName', '$dotName', ftypes.$spec"
    }
  }

  // Endianness of the read method currently being emitted. Value instances
  // are shown once, at the end of the plain `_read`, not in `_read_le/_be`.
  private var curReadEndian: Option[FixedEndian] = None

  override def readHeader(endian: Option[FixedEndian], isEmpty: Boolean): Unit = {
    curReadEndian = endian
    super.readHeader(endian, isEmpty)
    if (endian.isEmpty)
      typeProvider.nowClass.params.foreach(emitParamItem)
  }

  // Parameters aren't read from the stream, so show them as generated items.
  private def emitParamItem(p: ParamDefSpec): Unit = {
    val value = privateMemberName(p.id)
    def emitGuarded(body: => Unit): Unit = {
      out.puts(s"if $value ~= nil then")
      out.inc
      body
      out.dec
      out.puts("end")
    }
    p.dataType match {
      case _: NumericType | _: BooleanType | _: StrType | _: BytesType | _: EnumType =>
        emitGuarded {
          p.dataType match {
            case _: BytesType => emitBytesItem(p.id, p.dataType, value)
            case _ => emitScalarItem(p.id, p.dataType, value)
          }
        }
      case t if isObjectType(t) =>
        emitGuarded(emitObjectCopy(p.id, value))
      case at: ArrayType if isShownElement(at.elType) && !isDynamicType(at.elType) =>
        emitGuarded {
          out.puts(s"for _, _el in ipairs($value) do")
          out.inc
          at.elType match {
            case t if isObjectType(t) => emitObjectCopy(p.id, "_el")
            case _: BytesType => emitBytesItem(p.id, at.elType, "_el")
            case _ => emitScalarItem(p.id, at.elType, "_el")
          }
          out.dec
          out.puts("end")
        }
      case _ =>
    }
  }

  // Instances are lazy getters that nothing calls during dissection, so they
  // never reached the packet tree. Evaluate them at the end of `_read`, in
  // declaration order:
  //  * value instances are added as *generated* items (Wireshark renders those
  //    in [square brackets], like a computed IPv4 checksum);
  //  * parse instances (`pos:`/`io:`/`size:` based reads) add their own tree
  //    items from inside their getter, so it is enough to trigger the getter.
  // Each evaluation runs under pcall so an instance that can't be computed
  // (nil operand, position outside the packet, etc.) doesn't abort the dissector.
  // Exception: an object that repeats one of its parents (see
  // classConstructorHeader) doesn't expand further objects, which would otherwise
  // recurse until Lua's stack overflows. Its getters still work on demand.
  override def readFooter(): Unit = {
    if (curReadEndian.isEmpty) {
      typeProvider.nowClass.instances.foreach {
        case (instName, vi: ValueInstanceSpec) => emitValueInstanceItem(instName, vi)
        case (instName, _: ParseInstanceSpec) => emitParseInstanceEval(instName)
      }
    }
    super.readFooter()
  }

  // Triggers the lazy getter of a parse instance so that it populates the tree.
  // A parse instance seeks the stream and restores the position only when it
  // finishes successfully; if the getter raises (e.g. `pos:` beyond the end of
  // the packet) the stream would stay at the instance's offset, and the parent
  // type - which is still in the middle of its own `_read` - would continue
  // reading from the wrong place. So the position is restored unconditionally.
  private def emitParseInstanceEval(instName: InstanceIdentifier): Unit = {
    val guarded = needsRecursionGuard
    out.puts(if (guarded) "if not self._ks_repeated then" else "do")
    out.inc
    out.puts(s"local _pos = $privateIoName:pos()")
    out.puts(s"pcall(function() return self.${publicMemberName(instName)} end)")
    out.puts(s"$privateIoName:seek(_pos)")
    out.dec
    out.puts("end")
  }

  private def privateIoName: String = "self._io"

  private def emitValueInstanceItem(instName: InstanceIdentifier, vi: ValueInstanceSpec): Unit =
    vi.dataTypeOpt match {
      case None => // type undecided, nothing sensible to display
      case Some(t) if isObjectType(t) => emitValueInstanceObject(instName, vi)
      case Some(t) if isDynamicType(t) => emitValueInstanceDynamic(instName, vi, t)
      case Some(at: ArrayType) if isShownElement(at.elType) =>
        emitValueInstanceArray(instName, vi, at.elType)
      case Some(_: ArrayType | KaitaiStreamType | OwnedKaitaiStreamType) =>
        // nested arrays/streams (`_io`) have no single-value Wireshark
        // representation: they are Lua tables, which tree:add() rejects
        // for any ftype. The lazy getter still exists, so other expressions
        // (e.g. `one_or_two_io.size`) keep working.
      case Some(dataType) => emitValueInstanceField(instName, vi, dataType)
    }

  // A value instance of a user type (e.g. `header.as<foo>`), or of a type only
  // known to be some struct (e.g. `flag ? a : b`), refers to an object
  // that has been parsed already: show it again under the instance's name.
  // The copy is added to `item` directly, so it isn't recorded: aliases are not
  // mirrored again as part of other aliases, which keeps the tree from blowing up.
  private def emitValueInstanceObject(instName: InstanceIdentifier, vi: ValueInstanceSpec): Unit = {
    val guarded = needsRecursionGuard
    if (guarded) {
      out.puts("if not self._ks_repeated then")
      out.inc
    }
    emitValueInstanceEval(vi, vi.value)
    out.puts("if _ok and _val ~= nil then")
    out.inc
    emitObjectCopy(instName, "_val")
    out.dec
    out.puts("end")
    out.dec
    out.puts("end") // of the `do` opened by emitValueInstanceEval
    if (guarded) {
      out.dec
      out.puts("end")
    }
  }

  private def emitObjectCopy(id: Identifier, obj: String): Unit = {
    // `_tree` is nil for objects that have no tree items, e.g. opaque types
    out.puts(s"if $obj._tree and not ks_is_enclosing($obj, self) then")
    out.inc
    out.puts(s"local _item = self._tree.item:add('${publicMemberName(id)}')")
    out.puts("_item:set_generated()")
    out.puts(s"ks_tree(_item):mirror($obj._tree)")
    out.dec
    out.puts("end")
  }

  // Shows an array the way a repeated attribute is shown: one item per element,
  // all under the instance's name.
  private def emitValueInstanceArray(instName: InstanceIdentifier, vi: ValueInstanceSpec, elType: DataType): Unit = {
    val guarded = mayBeObject(typeProvider.nowClass, vi.value, elType) && needsRecursionGuard
    if (guarded) {
      out.puts("if not self._ks_repeated then")
      out.inc
    }
    emitValueInstanceEval(vi, vi.value)
    out.puts("if _ok and _val ~= nil then")
    out.inc
    out.puts("for _, _el in ipairs(_val) do")
    out.inc
    elType match {
      case t if isObjectType(t) => emitObjectCopy(instName, "_el")
      case t if isDynamicType(t) => emitDynamicItem(instName, vi.value, t, "_el")
      case _: BytesType => emitBytesItem(instName, elType, "_el")
      case _ => emitScalarItem(instName, elType, "_el")
    }
    out.dec
    out.puts("end")
    out.dec
    out.puts("end")
    out.dec
    out.puts("end") // of the `do` opened by emitValueInstanceEval
    if (guarded) {
      out.dec
      out.puts("end")
    }
  }

  private def emitBytesItem(instName: Identifier, dataType: DataType, value: String): Unit = {
    // Wireshark takes the bytes of an item from a tvb range, so computed bytes
    // get a small tvb of their own. An empty one can't be made.
    val shortName = publicMemberName(instName)
    out.puts(s"local _value = #$value > 0 and ByteArray.new($value, true):tvb('$shortName')() or $value")
    emitScalarItem(instName, dataType, "_value")
  }

  private def emitValueInstanceDynamic(instName: InstanceIdentifier, vi: ValueInstanceSpec, dataType: DataType): Unit = {
    val guarded = mayBeObject(typeProvider.nowClass, vi.value, dataType) && needsRecursionGuard
    if (guarded) {
      out.puts("if not self._ks_repeated then")
      out.inc
    }
    emitValueInstanceEval(vi, vi.value)
    out.puts("if _ok and _val ~= nil then")
    out.inc
    emitDynamicItem(instName, vi.value, dataType, "_val")
    out.dec
    out.puts("end")
    out.dec
    out.puts("end") // of the `do` opened by emitValueInstanceEval
    if (guarded) {
      out.dec
      out.puts("end")
    }
  }

  // Shows a value whose kind is only known at run time, e.g. the result of a
  // `switch-on`: one branch per kind the value can have, each with its own field.
  private def emitDynamicItem(instName: InstanceIdentifier, expr: Ast.expr, dataType: DataType, value: String): Unit = {
    val known: Option[List[DataType]] = dataType match {
      case st: SwitchType => Some(leafTypes(st))
      case _ => possibleTypes(typeProvider.nowClass, expr)
    }
    // if the types can't be told, be prepared for any of them
    val types = known.getOrElse(List(KaitaiStructType, CalcIntType, CalcFloatType, CalcBooleanType, CalcBytesType))

    val enums = types.collect { case et: EnumType => et }
    val ints = types.collect {
      case t: IntType => t
      case t: BitsType => t
      case t: EnumType => t
    }

    var keyword = "if"
    def branch(condition: String)(body: => Unit): Unit = {
      out.puts(s"$keyword $condition then")
      keyword = "elseif"
      out.inc
      body
      out.dec
    }

    if (types.exists(isObjectType))
      branch(s"type($value) == 'table' and $value._tree") {
        emitObjectCopy(instName, value)
      }
    if (ints.nonEmpty) {
      // an enum value is a table, or a plain number if the enum doesn't list it
      val isEnum = if (enums.nonEmpty) s" or (type($value) == 'table' and $value.label ~= nil)" else ""
      branch(s"math.type($value) == 'integer'$isEnum") {
        ints.distinct match {
          // one and the same enum: keep its value names
          case List(et: EnumType) => emitScalarItem(instName, et, value)
          case List(t) => emitScalarItem(instName, t, value)
          case _ =>
            val number = if (enums.nonEmpty) s"(type($value) == 'table' and $value.value or $value)" else value
            val specs = ints.map {
              case et: EnumType => attr2wireshark(et.basedOn)
              case t => attr2wireshark(t)
            }
            mergeIntSpecs(specs.distinct).foreach(spec => emitScalarItem(instName, CalcIntType, number, Some(spec)))
        }
      }
    }
    if (types.exists(_.isInstanceOf[FloatType]))
      branch(s"math.type($value) == 'float'") {
        emitScalarItem(instName, CalcFloatType, value)
      }
    if (types.exists(_.isInstanceOf[BooleanType]))
      branch(s"type($value) == 'boolean'") {
        emitScalarItem(instName, CalcBooleanType, value)
      }
    // Strings and byte arrays are both Lua strings and can't be told apart at
    // run time: if both are possible, show the raw bytes.
    if (types.exists(_.isInstanceOf[BytesType]))
      branch(s"type($value) == 'string'") {
        emitBytesItem(instName, CalcBytesType, value)
      }
    else if (types.exists(_.isInstanceOf[StrType]))
      branch(s"type($value) == 'string'") {
        emitScalarItem(instName, CalcStrType, value)
      }
    if (keyword == "elseif")
      out.puts("end")
  }

  // Opens a `do` block declaring `_ok` and `_val`, the result of a value
  // instance. The caller closes the block.
  private def emitValueInstanceEval(vi: ValueInstanceSpec, expr: Ast.expr): Unit = {
    val valueLua = translator.translate(expr)
    out.puts("do")
    out.inc
    out.puts("local _ok, _val = pcall(function()")
    out.inc
    vi.ifExpr match {
      case Some(cond) =>
        out.puts(s"if ${translator.translate(cond)} then return $valueLua end")
        out.puts("return nil")
      case None =>
        out.puts(s"return $valueLua")
    }
    out.dec
    out.puts("end)")
  }

  private def emitValueInstanceField(instName: InstanceIdentifier, vi: ValueInstanceSpec, dataType: DataType): Unit = {
    // For `enum:` the parser wrapped the expression in EnumById; the tree needs
    // the plain number (Wireshark applies the valuestring itself), so unwrap it.
    val rawExpr = vi.value match {
      case Ast.expr.EnumById(_, inner, _) => inner
      case other => other
    }
    emitValueInstanceEval(vi, rawExpr)
    out.puts("if _ok and _val ~= nil then")
    out.inc
    dataType match {
      case _: BytesType => emitBytesItem(instName, dataType, "_val")
      case _ => emitScalarItem(instName, dataType, "_val")
    }
    out.dec
    out.puts("end")
    out.dec
    out.puts("end")
  }

  private def emitScalarItem(
    instName: Identifier,
    dataType: DataType,
    value: String,
    specOverride: Option[String] = None
  ): Unit = {
    val spec = specOverride.getOrElse(attr2wireshark(dataType))
    val shortName = publicMemberName(instName)
    val dotName = filterName(instName)
    val fieldRef = registerProtoField(protoFieldName(instName), protoFieldArgs(shortName, dotName, spec, dataType))
    // enum values are wrapped in a table at run time, the field takes the number
    val number = dataType match {
      case _: EnumType => s"(type($value) == 'table' and $value.value or $value)"
      case _ => value
    }
    // No tvb range here on purpose: a value instance isn't backed by any actual
    // bytes, and self._io:pos() can land exactly at the end of a byte-limited
    // substream, which some TVBStream wrappers reject as "out of bounds" even
    // for a zero-length range. tree:add(protofield, value) - value with no
    // range - is the standard wslua idiom for a purely computed/generated item.
    out.puts(s"local _item = self._tree:add($fieldRef, ${wrap64(spec, number)})")
    out.puts("_item:set_generated()")
  }

  override def attrUserTypeParse(id: Identifier, dataType: UserType, io: String, rep: RepeatSpec, defEndian: Option[FixedEndian], assignType: DataType): Unit = {
    var tvbCalcSize = true
    var tvb = s"$io._io.tvb(_offset, 0)"
    val newIO = dataType match {
      case knownSizeType: UserTypeFromBytes =>
        // we have a fixed buffer, thus we shall create separate IO for it.
        // The item covers all consumed bytes, incl. terminator and padding.
        tvb = s"_range"
        tvbCalcSize = false
        createSubstream(id, knownSizeType.bytes, io, rep, defEndian)
      case _: UserTypeInstream =>
        // no fixed buffer, just use regular IO
        io
    }
    val expr = parseExpr(dataType, newIO, defEndian)
    out.puts(s"local _tree = self._tree:add($tvb, '${publicMemberName(id)}')")
    // Only the `autoRead = true` path of the base attrUserTypeParse is supported:
    // the constructor of the generated class calls _read() by itself, so a plain
    // assignment is enough. With `autoRead = false` (--no-auto-read, --debug or
    // `ks-debug: true`) the base class would additionally call userTypeDebugRead()
    // here, but the generated dissector never calls obj:_read() on the top-level
    // object either, so that mode can't work for this target anyway.
    handleAssignment(id, expr, rep, false, dataType, dataType)
    if (tvbCalcSize) {
      out.puts(s"_tree:set_len($io:pos() - _offset)")
    }
  }

  // Display filter name of a field, made of .ksy ids and always starting with the
  // protocol's own name, so that dissectors bundling the same import don't share
  // names: `<proto>.<type>.<field>`, or `<proto>.<import>.<type>.<field>` for a
  // field of an imported spec.
  private def filterName(id: Identifier): String = {
    // not `topClass`, which is the module being compiled
    val protoId = typeProvider.allClasses.firstSpec.name.head
    val typePath = typeProvider.nowClass.name
    val path = if (typePath.head == protoId) typePath else protoId :: typePath
    (path :+ publicMemberName(id)).mkString(".")
  }

  def protoFieldName(id: Identifier): String = {
    val prefix = typeProvider.nowClass.name.map(x => type2class(x)).mkString("_")
    s"${prefix}_${publicMemberName(id)}"
  }

  // attrParse (CommonReads.scala) calls attrDebugStart(id, attr.dataType, ...)
  // *before* dispatching into attrParse2/parseExpr. For an attribute with
  // `enum:` set, attr.dataType is EnumType(name, basedOn) - the enum wrapper
  // itself, not the underlying int type - and attrParse2's `case t: EnumType`
  // branch then calls parseExpr(t.basedOn, ...) to do the actual read, then
  // wraps the result via translator.doEnumById(...) before assignment. So by
  // the time handleAssignmentSimple runs, self.<field> holds an enum-wrapped
  // Lua value, not a plain number - useless for Wireshark's tree:add, which
  // needs a number matching the field's ftype.
  //
  // We track which attribute (if any) currently being read is enum-typed, so
  // parseExpr can stash the *raw* read result in a `_raw_<name>` local before
  // it gets wrapped, and attrDebugEnd can hand that raw local to Wireshark
  // instead of the enum object.
  private var curEnumAttrId: Option[Identifier] = None

  // ClassCompiler.compileAttrReaders calls attributeDoc for every seq attribute
  // with a `doc:`, expecting it to sit right above the generated reader/getter.
  // Lua's attributeReader is a no-op though, so that call landed in a totally
  // separate pass from _read() - the comments ended up dumped in a disconnected
  // block, detached from the code they describe. We suppress it here for seq
  // attributes (NamedIdentifier/NumberedIdentifier/etc.) and instead emit the
  // doc comment ourselves in attrDebugStart, right above the actual read.
  // compileInstanceDoc reuses this same hook with an InstanceIdentifier though,
  // and that placement (right above the property getter) is already correct,
  // so we let it through unchanged.
  override def attributeDoc(id: Identifier, doc: DocSpec): Unit = id match {
    case _: InstanceIdentifier => super.attributeDoc(id, doc)
    case _ => // emitted inline in _read() instead - see attrDebugStart
  }

  // The dissector can't work without the attribute positions that the
  // attrDebugStart/attrDebugEnd hooks provide (they build the `_offset` locals
  // and the tree:add(...) calls), so always request them instead of requiring
  // the user to pass --read-pos. The base implementation only returns true when
  // config.readStoresPos is set; we keep its identifier filter and drop that
  // condition. Note this deliberately does NOT touch config.autoRead, so the
  // constructor still runs _read() on its own (--debug would disable that).
  override def attrDebugNeeded(attrId: Identifier): Boolean = attrId match {
    case _: NamedIdentifier | _: NumberedIdentifier | _: InstanceIdentifier => true
    case _ => false
  }

  override def attrDebugStart(attrId: Identifier, attrType: DataType, io: Option[String], rep: RepeatSpec): Unit = {
    // For `repeat:` attributes CommonReads calls this twice: once before the loop
    // (rep == NoRepeat) and once per element inside it (rep == the real repeat spec).
    // Only the first call gets the doc comment, so it appears once, above the loop.
    if (rep == NoRepeat) {
      typeProvider.nowClass.seq.find(_.id == attrId).foreach { attr =>
        if (!attr.doc.isEmpty) universalDoc(attr.doc)
      }
    }

    curEnumAttrId = attrType match {
      case EnumType(_, _, _) => Some(attrId)
      case _ => None
    }
    io match {
      case Some(ioStr) => out.puts(s"local _offset = $ioStr:pos()")
      case None => // value instance (computed, not parsed from a stream) - nothing to snapshot
    }
  }

  // Repeat spec the attribute was *declared* with. attrDebugEnd's `repeat`
  // argument can't tell us: the call after the loop passes NoRepeat too.
  private def declaredRepeat(id: Identifier): RepeatSpec = {
    val found: Option[RepeatSpec] = id match {
      case iid: InstanceIdentifier =>
        typeProvider.nowClass.instances.get(iid).collect {
          case p: ParseInstanceSpec => p.cond.repeat
        }
      case _ =>
        typeProvider.nowClass.seq.find(_.id == id).map(_.cond.repeat)
    }
    found.getOrElse(NoRepeat)
  }

  // A `switch-on` attribute has no single DataType, so attr2wireshark can't map
  // it directly. Wireshark needs exactly one ProtoField per name, so pick one
  // ftype able to carry every case's value, or None if there isn't a sensible one.
  // Only plain integer / float / bytes / string cases are supported; a switch with
  // user-type cases (each already gets its own subtree) or enum cases (the value
  // is enum-wrapped, not a plain number) gets no scalar field.
  private def switchFieldSpec(st: SwitchType): Option[String] = {
    val caseTypes = st.cases.values.toList
    if (caseTypes.isEmpty) return None
    val simple = caseTypes.forall {
      case _: UserType | _: SwitchType | _: ArrayType | _: EnumType => false
      case _ => true
    }
    if (!simple) return None

    val specs = caseTypes.map(attr2wireshark).distinct
    if (specs.size == 1) return Some(specs.head)

    mergeIntSpecs(specs)
  }

  // Mixed integer widths/signedness (e.g. u1/u2/u4/u8): use the smallest ftype
  // that holds all of them.
  private def mergeIntSpecs(specs: List[String]): Option[String] = {
    if (specs.size == 1) return Some(specs.head)

    val IntSpec = "(U?INT)(\\d+)".r
    val parsed = specs.collect { case IntSpec(kind, w) => (kind == "INT", w.toInt) }
    if (parsed.size != specs.size) return None
    val anySigned = parsed.exists(_._1)
    val width =
      if (anySigned && parsed.exists(!_._1)) 64 // mixed signedness: be safe
      else parsed.map(_._2).max
    Some(s"${if (anySigned) "INT" else "UINT"}$width")
  }

  override def attrDebugEnd(attrName: Identifier, attrType: DataType, io: String, repeat: RepeatSpec): Unit = {
    attrType match {
      case _:UserType | _:ArrayType => {}
      case _ if repeat == NoRepeat && declaredRepeat(attrName) != NoRepeat =>
        // After-the-loop call of a repeated attribute: every element already got
        // its own tree item inside the loop, and there is no scalar for the array.
      case st: SwitchType =>
        // The cases were already parsed (each assigns self.<name>); show the
        // result as one field. When no case matched, self.<name> is nil.
        switchFieldSpec(st) match {
          case Some(spec) =>
            emitAttrField(attrName, attrType, spec, io, repeat, guardCond = Some(v => s"$v ~= nil"))
          case None if st.cases.values.exists(_.isInstanceOf[BytesType]) && !st.cases.values.exists(_.isInstanceOf[StrType]) =>
            // Mixed user-type / bytes switch (e.g. an `else` bytes fallback):
            // user-type cases already have a subtree, so emit the bytes field
            // only when the parsed value is a Lua string.
            emitAttrField(attrName, attrType, "BYTES", io, repeat, guardCond = Some(v => s"type($v) == 'string'"))
          case None =>
        }
      case _ =>
        emitAttrField(attrName, attrType, attr2wireshark(attrType), io, repeat, guardCond = None)
    }
  }

  private def emitAttrField(
    attrName: Identifier,
    attrType: DataType,
    spec: String,
    io: String,
    repeat: RepeatSpec,
    guardCond: Option[String => String]
  ): Unit = {
    // publicMemberName: an instance is shown as `header`, not as `_m_header`
    val shortName = publicMemberName(attrName)
    val dotName = filterName(attrName)
    val fieldRef = registerProtoField(protoFieldName(attrName), protoFieldArgs(shortName, dotName, spec, attrType))

    // For enum fields self.<n> holds the enum-wrapped value, not a plain
    // number - use the raw value stashed by parseExpr() instead.
    val valueSrc = attrType match {
      case EnumType(_, _, _) => s"_raw_${idToStr(attrName)}"
      case _ =>
        val arr = privateMemberName(attrName)
        // In-loop call: the element just parsed is the last array entry.
        // `#arr` works for repeat-eos, repeat-expr and repeat-until alike.
        if (repeat == NoRepeat) arr else s"$arr[#$arr]"
    }
    val addStmt = if (spec == "BYTES") {
      s"TVBStream.add_bytes(self._tree, $fieldRef, $io._io.tvb, _offset, $io:pos() - _offset, $valueSrc, '$shortName')"
    } else {
      s"self._tree:add($fieldRef, $io._io.tvb(_offset, $io:pos() - _offset), ${wrap64(spec, valueSrc)})"
    }
    guardCond match {
      case Some(cond) =>
        out.puts(s"if ${cond(valueSrc)} then")
        out.inc
        out.puts(addStmt)
        out.dec
        out.puts("end")
      case None =>
        out.puts(addStmt)
    }
  }

  override def parseExpr(dataType: DataType, io: String, defEndian: Option[FixedEndian]): String = {
    val raw = dataType match {
      case t: ReadableType =>
        s"$io:read_${t.apiCall(defEndian)}()"
      case blt: BytesLimitType =>
        s"$io:read_bytes(${expression(blt.size)})"
      case _: BytesEosType =>
        s"$io:read_bytes_full()"
      case BytesTerminatedType(terminator, include, consume, eosError, _) =>
        // `terminator` is a Seq[Byte]; interpolating it directly would emit
        // Scala's toString (e.g. "List(0)"), which is not valid Lua.
        if (terminator.length == 1) {
          // Runtime compares c:byte() == term, so pass an unsigned integer
          // (Scala bytes are signed, hence the mask).
          val term = terminator.head & 0xFF
          s"$io:read_bytes_term($term, $include, $consume, $eosError)"
        } else {
          // Multi-byte terminator: runtime expects a Lua string and uses
          // #term as the unit size. \xNN escapes are valid since Lua 5.2.
          val term = terminator.map(b => "\\x%02x".format(b & 0xFF)).mkString("\"", "", "\"")
          s"$io:read_bytes_term_multi($term, $include, $consume, $eosError)"
        }
      case BitsType1(bitEndian) =>
        s"$io:read_bits_int_${bitEndian.toSuffix}(1) ~= 0"
      case BitsType(width: Int, bitEndian) =>
        s"$io:read_bits_int_${bitEndian.toSuffix}($width)"
      case t: UserType =>
        val addParams = Utils.join(t.args.map((a) => translator.translate(a)), "", ", ", ", ")
        // Opaque types are dissectors generated separately: they need the tree,
        // but get no parent and no root, as in the other targets.
        val addArgs = if (t.isOpaque) {
          ", _tree"
        } else {
          val parent = t.forcedParent match {
            case Some(USER_TYPE_NO_PARENT) => "nil"
            case Some(fp) => translator.translate(fp)
            case None => "self"
          }
          val addEndian = t.classSpec.get.meta.endian match {
            case Some(InheritedEndian) => ", self._is_le"
            case _ => ""
          }
          s", _tree, $parent, self._root$addEndian"
        }
        s"${types2class(t.classSpec.get.name)}($addParams$io$addArgs)"
    }

    // If attrDebugStart just told us this read belongs to an enum-typed
    // attribute, capture the raw value in a named local instead of returning
    // the read expression directly. Whatever wraps our return value in an
    // enum lookup (translator.doEnumById) will then wrap the local's name
    // instead of the raw read call, e.g.:
    //   local _raw_subtype = self._io:read_u1()
    //   self.subtype = Ieee1722Simple1.SubtypeEnum(_raw_subtype)
    // ...leaving `_raw_subtype` available for attrDebugEnd to hand to Wireshark.
    curEnumAttrId match {
      case Some(attrId) =>
        curEnumAttrId = None
        val rawVar = s"_raw_${idToStr(attrId)}"
        out.puts(s"local $rawVar = $raw")
        rawVar
      case None =>
        raw
    }
  }

  // Stream that the bytes of the current substream are read from. It isn't
  // always self._io (instances with `io:`), and allocateIO isn't told.
  private var substreamParentIo: String = privateIoName

  override def createSubstream(id: Identifier, bt: BytesType, io: String, rep: RepeatSpec, defEndian: Option[FixedEndian]): String = {
    substreamParentIo = io
    super.createSubstream(id, bt, io, rep, defEndian)
  }

  // The substream must consist of the bytes that are left *after* terminator,
  // padding and `process:` handling (the `_raw_*` value), not of everything
  // consumed from the parent stream.
  override def allocateIO(varName: Identifier, rep: RepeatSpec): String = {
    val io = substreamParentIo
    val data = getRawIdExpr(varName, rep)
    val name = idToStr(varName).stripPrefix("_raw_")

    // `io` may itself be called `_io`: use it before declaring the new `_io`
    out.puts(s"local _range = $io._io.tvb(_offset, $io:pos() - _offset)")
    out.puts(s"local _tvb = TVBStream.substream_tvb($io._io.tvb, _offset, $data, '$name')")
    out.puts(s"local _io = $kstreamName(TVBStream(_tvb))")
    "_io"
  }
}

object WiresharkLuaCompiler extends LanguageCompilerStatic
    with UpperCamelCaseClasses
    with StreamStructNames
    with ExceptionNames {
  override def getCompiler(
    tp: ClassTypeProvider,
    config: RuntimeConfig
  ): LanguageCompiler = new WiresharkLuaCompiler(tp, config)

  def idToStr(id: Identifier): String =
    id match {
      case SpecialIdentifier(name) => name
      case NamedIdentifier(name) => name
      case NumberedIdentifier(idx) => s"_${NumberedIdentifier.TEMPLATE}$idx"
      case InstanceIdentifier(name) => s"_m_$name"
      case RawIdentifier(innerId) => s"_raw_${idToStr(innerId)}"
    }

  def publicMemberName(id: Identifier): String =
    id match {
      case InstanceIdentifier(name) => name
      case _ => idToStr(id)
    }

  override def kstructName: String = "KaitaiStruct"
  override def kstreamName: String = "KaitaiStream"
  override def ksErrorName(err: KSError): String = err.name

  def types2class(name: List[String]): String =
    name.map(x => type2class(x)).mkString(".")
}
