package io.kaitai.struct

import io.kaitai.struct.CompileLog.FileSuccess
import io.kaitai.struct.format.{ClassSpec, ClassSpecs}
import io.kaitai.struct.languages.WiresharkLuaCompiler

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
) extends ClassCompiler(classSpecs, topClass, config, WiresharkLuaCompiler) {

  override def compile: CompileLog.SpecSuccess = {
    // `classSpecs` holds the input spec and the transitive closure of its imports
    if (topClass ne classSpecs.firstSpec)
      return CompileLog.SpecSuccess(lang.type2class(topClassName.head), List())

    val imported = classSpecs.toList.sortBy(_._1).map(_._2).filter(_ ne topClass)
    val modules = topClass :: imported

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
}
