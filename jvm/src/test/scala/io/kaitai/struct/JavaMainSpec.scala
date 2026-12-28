package io.kaitai.struct

import io.kaitai.struct.formats.JavaKSYParser
import io.kaitai.struct.languages.WiresharkLuaCompiler
import org.scalatest.funsuite.AnyFunSuite

import java.nio.charset.StandardCharsets
import java.nio.file.Files

class JavaMainSpec extends AnyFunSuite {
  test("parses a Wireshark table and numeric pattern") {
    val config = JavaMain.parseCommandLine(
      Array("-t", "wireshark", "--wireshark-table=ethertype", "--wireshark-pattern=0x88b5", "input.ksy")
    )

    assert(config.exists(_.runtime.wiresharkTable.contains("ethertype")))
    assert(config.exists(_.runtime.wiresharkPattern.contains(0x88b5L)))
  }

  test("requires both Wireshark table and pattern options") {
    val config = JavaMain.parseCommandLine(
      Array("-t", "wireshark", "--wireshark-table=ethertype", "input.ksy")
    )

    assert(config.isEmpty)
  }

  test("rejects a negative Wireshark pattern") {
    val config = JavaMain.parseCommandLine(
      Array("-t", "wireshark", "--wireshark-table=udp.port", "--wireshark-pattern=-1", "input.ksy")
    )

    assert(config.isEmpty)
  }

  test("CLI registration replaces registrations from the KSY metadata") {
    val source =
      """meta:
        |  id: registration_precedence
        |  endian: le
        |  -x-wireshark:
        |    table: ethertype
        |    pattern: 0x88b5
        |seq:
        |  - id: value
        |    type: u1
        |""".stripMargin
    val sourceFile = Files.createTempFile("wireshark-registration-", ".ksy")

    try {
      Files.write(sourceFile, source.getBytes(StandardCharsets.UTF_8))
      val (specsOpt, problems) =
        JavaKSYParser.localFileToSpecs(sourceFile.toString, JavaMain.CLIConfig())
      assert(specsOpt.isDefined, problems.mkString("\n"))
      val specs = specsOpt.get
      val result = Main.compile(
        specs,
        specs.firstSpec,
        WiresharkLuaCompiler,
        RuntimeConfig(wiresharkTable = Some("udp.port"), wiresharkPattern = Some(53L))
      )
      val lua = result.files.map(_.contents).mkString("\n")

      assert(lua.contains("DissectorTable.get('udp.port')"))
      assert(lua.contains("dt_udp_port:add(53, proto)"))
      assert(!lua.contains("DissectorTable.get('ethertype')"))
    } finally {
      Files.deleteIfExists(sourceFile)
    }
  }
}
