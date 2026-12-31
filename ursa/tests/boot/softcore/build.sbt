// VexRiscv from its own sources (VEXRISCV, a clone), with our choice of plugins
val spinal = "1.13.0"
scalaVersion := "2.12.18"
Compile / unmanagedSourceDirectories += file(sys.env("VEXRISCV")) / "src/main/scala"
libraryDependencies ++= Seq(
  "com.github.spinalhdl" %% "spinalhdl-core" % spinal,
  "com.github.spinalhdl" %% "spinalhdl-lib" % spinal,
  compilerPlugin("com.github.spinalhdl" %% "spinalhdl-idsl-plugin" % spinal),
  "org.yaml" % "snakeyaml" % "1.8")
fork := true
