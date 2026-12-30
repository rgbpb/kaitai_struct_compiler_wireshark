package io.kaitai.struct

import io.kaitai.struct.CompileLog.FileSuccess
import io.kaitai.struct.format.{ClassSpec, ClassSpecs}
import io.kaitai.struct.languages.WiresharkLuaCompiler
import io.kaitai.struct.problems.KSYParseError

/**
  * Emits one self-contained dissector per input .ksy: the classes of the input
  * spec and of everything it imports (directly or indirectly) go into the same
  * file, which declares one `Proto` and registers it once.
  *
  * Imports are not compiled into files of their own. An imported spec gets its
  * own dissector only if it is given to the compiler as an input itself.
  * Opaque types are not known to the compiler and are still `require`d.
  */
class WiresharkClassCompiler(
  classSpecs: ClassSpecs,
  topClass: ClassSpec,
  config: RuntimeConfig
) extends ClassCompiler(
  classSpecs,
  topClass,
  // `ks-debug`, `--debug` and `--no-auto-read` let the caller decide when to
  // run `_read()`. A dissector has no such caller: it always parses everything,
  // and the tree built up to a parse error stays visible anyway. Constructors
  // therefore always read, also in opaque types, which are compiled separately.
  config.copy(autoRead = true),
  WiresharkLuaCompiler
) {

  override def compile: CompileLog.SpecSuccess = {
    // `classSpecs` holds the input spec and the transitive closure of its imports
    if (topClass ne classSpecs.firstSpec)
      return CompileLog.SpecSuccess(lang.type2class(topClassName.head), List())

    val imported = classSpecs.toList.sortBy(_._1).map(_._2).filter(_ ne topClass)
    val modules = topClass :: imported

    checkLuaNameClashes(modules)

    lang.fileHeader(topClassName.head)
    modules.foreach { module =>
      // `_root` in expressions is resolved against the module being compiled
      provider.topClass = module
      TypeProcessor.getExternalTypes(module).filter(_.isOpaque).foreach(lang.externalTypeDeclaration)
      compileClass(module)
    }
    provider.topClass = topClass
    lang.fileFooter(topClassName.head)

    CompileLog.SpecSuccess(
      lang.type2class(topClassName.head),
      lang.results(topClass).map { case (fileName, contents) => FileSuccess(fileName, contents) }.toList
    )
  }

  private def luaClassName(name: List[String]): String =
    name.map(lang.type2class).mkString(".")

  /**
    * Aborts if two types or enums of the dissector get the same Lua name, as the
    * second definition would silently replace the first one. This happens with
    * ids that differ only in underscores (`a_1` and `a1`), and with a type and
    * an enum of the same name in one scope.
    */
  private def checkLuaNameClashes(modules: List[ClassSpec]): Unit = {
    // Lua name -> what already uses it
    val used = scala.collection.mutable.Map[String, String]()

    def claim(luaName: String, what: String, path: List[String], spec: ClassSpec): Unit =
      used.get(luaName) match {
        case Some(other) =>
          throw KSYParseError(
            s"$other and $what both get the Lua name `$luaName` in the Wireshark dissector; rename one of them",
            path,
            spec.fileName
          ).toException
        case None =>
          used(luaName) = what
      }

    def checkClass(spec: ClassSpec): Unit = {
      val luaName = luaClassName(spec.name)
      claim(luaName, s"type `${spec.name.mkString("::")}`", spec.path, spec)
      spec.enums.foreach { case (enumName, enumSpec) =>
        claim(
          s"$luaName.${lang.type2class(enumName)}",
          s"enum `${(spec.name :+ enumName).mkString("::")}`",
          enumSpec.path,
          spec
        )
      }
      spec.types.foreach { case (_, nested) => checkClass(nested) }
    }

    modules.foreach(checkClass)

    // Opaque types are defined elsewhere, but their names are used here
    modules.flatMap { module =>
      TypeProcessor.getExternalTypes(module).filter(_.isOpaque).map(t => (t.name, module))
    }.sortBy(_._1.mkString("::")).distinctBy(_._1).foreach { case (name, module) =>
      claim(luaClassName(name), s"opaque type `${name.mkString("::")}`", module.path, module)
    }
  }
}
