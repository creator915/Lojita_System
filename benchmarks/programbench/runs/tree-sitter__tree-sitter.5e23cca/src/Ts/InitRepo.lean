import Ts.Types
namespace Ts.InitRepo
open Ts.Types

-- Split on punctuation, lower-to-upper transitions and acronym boundaries.
def words (name : String) : List String := Id.run do
  let mut acc := []
  let mut w := ""
  let cs := name.toList
  for (c, next) in cs.zip (cs.drop 1 ++ [' ']) do
    if c.isAlphanum then
      if c.isUpper && !w.isEmpty && (!w.toList.getLast!.isUpper || next.isLower) then
        acc := w.toLower :: acc
        w := ""
      w := w.push c
    else if !w.isEmpty then
      acc := w.toLower :: acc
      w := ""
  return (if w.isEmpty then acc else w.toLower :: acc).reverse

structure Params where
  rawName : String
  snake : String
  flat : String
  upper : String
  kebab : String
  pascal : String
  camel : String
  title : String
  version : String
  license : String
  description : String
  repo : String
  repoRaw : String
  goModule : String
  funding : String
  author : String
  email : String
  pyName : String
  npmAuthor : String
  npmFunding : String
  developer : String

def params (g m : J) : Params :=
  let name := g.string "name"
  let parts := words name
  let snake := String.intercalate "_" parts
  let kebab := String.intercalate "-" parts
  let pascal := String.join (parts.map String.capitalize)
  let camel := g.string "camelcase" pascal
  let links := m.get "links"
  let github := "https://github.com/tree-sitter/tree-sitter-"
  let repoRaw := links.string "repository" (github ++ name.toLower)
  let a := ((m.get "authors").items.head?).getD .null
  let npm := fun (key : String) (value : J) =>
    if value.fields.isEmpty && value.asStr.isEmpty then ""
    else "  " ++ quote key ++ ": " ++ render 16 2 value ++ ",\n"
  let xml := fun (k : String) =>
    if a.has k then "      <" ++ k ++ ">" ++ a.string k ++ "</" ++ k ++ ">\n" else ""
  { rawName := name, snake, flat := String.join parts, upper := snake.toUpper
    kebab, pascal, camel, title := g.string "title" pascal
    version := m.string "version", license := m.string "license" "MIT"
    description := m.string "description" (camel ++ " grammar for tree-sitter")
    repo := links.string "repository" (github ++ kebab), repoRaw
    goModule := (repoRaw.splitOn "://").getLast?.getD repoRaw
    funding := links.string "funding" "FUNDING_URL"
    author := a.string "name" ++ if a.has "email" then " <" ++ a.string "email" ++ ">" else ""
    email := a.string "email" "PARSER_AUTHOR_EMAIL"
    pyName := if a.has "name" then "name = " ++ quote (a.string "name") else ""
    npmAuthor := npm "author" a, npmFunding := if links.has "funding" && links.string "funding" == "" then "  \"funding\": \"\",\n" else npm "funding" (links.get "funding")
    developer := if !a.has "name" then "" else "    <developer>\n" ++
      xml "name" ++ xml "email" ++ xml "url" ++ "    </developer>\n" }

-- Zig fingerprints start with the package CRC. Use a reproducible suffix
-- instead of requesting random bytes from this pure generator.
def crcHex (s : String) : String := Id.run do
  let mut n : Nat := 0xffffffff
  for b in s.toUTF8.data do
    n := n ^^^ b.toNat
    for _ in [:8] do
      n := (n / 2) ^^^ ((n % 2) * 0xedb88320)
  n := n ^^^ 0xffffffff
  let mut digits := []
  for _ in [:8] do
    let d := n % 16
    digits := Char.ofNat (if d < 10 then 48 + d else 87 + d) :: digits
    n := n / 16
  return String.ofList digits

-- Scaffolding templates. Each target supplies both filenames and contents.
def pythonFiles (v : Params) : Assoc :=
  [("pyproject.toml",
      "[build-system]\nbuild-backend = \"setuptools.build_meta\"\nrequires      = [ \"setuptools>=62.4.0\", \"wheel\" ]\n\n[project]\nauthors = [ { email = \"" ++
        v.email ++
        "\", " ++
        v.pyName ++
        " } ]\nclassifiers = [\n  \"Intended Audience :: Developers\",\n  \"Topic :: Software Development :: Compilers\",\n  \"Topic :: Text Processing :: Linguistic\",\n  \"Typing :: Typed\",\n]\ndescription = \"" ++
        v.description ++
        "\"\nkeywords = [ \"incremental\", \"parsing\", \"tree-sitter\", \"" ++
        v.kebab ++
        "\" ]\nlicense.text = \"" ++
        v.license ++
        "\"\nname = \"tree-sitter-" ++
        v.kebab ++
        "\"\nreadme = \"README.md\"\nrequires-python = \">=3.10\"\nversion = \"" ++
        v.version ++
        "\"\n\n[project.urls]\nFunding  = \"" ++
        v.funding ++
        "\"\nHomepage = \"" ++
        v.repo ++
        "\"\n\n[project.optional-dependencies]\ncore = [ \"tree-sitter~=0.24\" ]\n\n[tool.cibuildwheel]\nbuild          = \"cp310-*\"\nbuild-frontend = \"build\"\n"),
   ("setup.py",
      "from os import path\nfrom sysconfig import get_config_var\n\nfrom setuptools import Extension, find_packages, setup\nfrom setuptools.command.build import build\nfrom setuptools.command.build_ext import build_ext\nfrom setuptools.command.egg_info import egg_info\nfrom wheel.bdist_wheel import bdist_wheel\n\n\nclass Build(build):\n    def run(self):\n        if path.isdir(\"queries\"):\n            dest = path.join(self.build_lib, \"tree_sitter_" ++
        v.rawName ++
        "\", \"queries\")\n            self.copy_tree(\"queries\", dest)\n        super().run()\n\n\nclass BuildExt(build_ext):\n    def build_extension(self, ext: Extension):\n        if self.compiler.compiler_type != \"msvc\":\n            ext.extra_compile_args = [\"-std=c11\", \"-fvisibility=hidden\"]\n        else:\n            ext.extra_compile_args = [\"/std:c11\", \"/utf-8\"]\n        if path.exists(\"src/scanner.c\"):\n            ext.sources.append(\"src/scanner.c\")\n        if ext.py_limited_api:\n            ext.define_macros.append((\"Py_LIMITED_API\", \"0x030A0000\"))\n        super().build_extension(ext)\n\n\nclass BdistWheel(bdist_wheel):\n    def get_tag(self):\n        python, abi, platform = super().get_tag()\n        if python.startswith(\"cp\") and not get_config_var(\"Py_GIL_DISABLED\"):\n            python, abi = \"cp310\", \"abi3\"\n        return python, abi, platform\n\n\nclass EggInfo(egg_info):\n    def find_sources(self):\n        super().find_sources()\n        self.filelist.recursive_include(\"queries\", \"*.scm\")\n        self.filelist.include(\"src/tree_sitter/*.h\")\n\n\nsetup(\n    packages=find_packages(\"bindings/python\"),\n    package_dir={\"\": \"bindings/python\"},\n    package_data={\n        \"tree_sitter_" ++
        v.snake ++
        "\": [\"*.pyi\", \"py.typed\"],\n        \"tree_sitter_" ++
        v.snake ++
        ".queries\": [\"*.scm\"],\n    },\n    ext_package=\"tree_sitter_" ++
        v.snake ++
        "\",\n    ext_modules=[\n        Extension(\n            name=\"_binding\",\n            sources=[\n                \"bindings/python/tree_sitter_" ++
        v.snake ++
        "/binding.c\",\n                \"src/parser.c\",\n            ],\n            define_macros=[\n                (\"PY_SSIZE_T_CLEAN\", None),\n                (\"TREE_SITTER_HIDE_SYMBOLS\", None),\n            ],\n            include_dirs=[\"src\"],\n            py_limited_api=not get_config_var(\"Py_GIL_DISABLED\"),\n        )\n    ],\n    cmdclass={\n        \"build\": Build,\n        \"build_ext\": BuildExt,\n        \"bdist_wheel\": BdistWheel,\n        \"egg_info\": EggInfo,\n    },\n    zip_safe=False\n)\n"),
   ("bindings/python/tests/test_binding.py",
      "from unittest import TestCase\n\nfrom tree_sitter import Language, Parser\nimport tree_sitter_" ++
        v.snake ++
        "\n\n\nclass TestLanguage(TestCase):\n    def test_can_load_grammar(self):\n        try:\n            Parser(Language(tree_sitter_" ++
        v.snake ++
        ".language()))\n        except Exception:\n            self.fail(\"Error loading " ++
        v.title ++
        " grammar\")\n"),
   ("bindings/python/tree_sitter_" ++
        v.snake ++
        "/py.typed",
      ""),
   ("bindings/python/tree_sitter_" ++
        v.snake ++
        "/binding.c",
      "#include <Python.h>\n\ntypedef struct TSLanguage TSLanguage;\n\nTSLanguage *tree_sitter_" ++
        v.snake ++
        "(void);\n\nstatic PyObject* _binding_language(PyObject *Py_UNUSED(self), PyObject *Py_UNUSED(args)) {\n    return PyCapsule_New(tree_sitter_" ++
        v.snake ++
        "(), \"tree_sitter.Language\", NULL);\n}\n\nstatic struct PyModuleDef_Slot slots[] = {\n#ifdef Py_GIL_DISABLED\n    {Py_mod_gil, Py_MOD_GIL_NOT_USED},\n#endif\n    {0, NULL}\n};\n\nstatic PyMethodDef methods[] = {\n    {\"language\", _binding_language, METH_NOARGS,\n     \"Get the tree-sitter language for this grammar.\"},\n    {NULL, NULL, 0, NULL}\n};\n\nstatic struct PyModuleDef module = {\n    .m_base = PyModuleDef_HEAD_INIT,\n    .m_name = \"_binding\",\n    .m_doc = NULL,\n    .m_size = 0,\n    .m_methods = methods,\n    .m_slots = slots,\n};\n\nPyMODINIT_FUNC PyInit__binding(void) {\n    return PyModuleDef_Init(&module);\n}\n"),
   ("bindings/python/tree_sitter_" ++
        v.snake ++
        "/__init__.py",
      "\"\"\"" ++
        v.description ++
        "\"\"\"\n\nfrom importlib.resources import files as _files\n\nfrom ._binding import language\n\n\ndef _get_query(name, file):\n    try:\n        query = _files(f\"{__package__}\") / file\n        globals()[name] = query.read_text()\n    except FileNotFoundError:\n        globals()[name] = None\n    return globals()[name]\n\n\ndef __getattr__(name):\n    if name == \"HIGHLIGHTS_QUERY\":\n        return _get_query(\"HIGHLIGHTS_QUERY\", \"queries/highlights.scm\")\n    if name == \"INJECTIONS_QUERY\":\n        return _get_query(\"INJECTIONS_QUERY\", \"queries/injections.scm\")\n    if name == \"LOCALS_QUERY\":\n        return _get_query(\"LOCALS_QUERY\", \"queries/locals.scm\")\n    if name == \"TAGS_QUERY\":\n        return _get_query(\"TAGS_QUERY\", \"queries/tags.scm\")\n\n    raise AttributeError(f\"module {__name__!r} has no attribute {name!r}\")\n\n\n__all__ = [\n    \"language\",\n    \"HIGHLIGHTS_QUERY\",\n    \"INJECTIONS_QUERY\",\n    \"LOCALS_QUERY\",\n    \"TAGS_QUERY\",\n]\n\n\ndef __dir__():\n    return sorted(__all__ + [\n        \"__all__\", \"__builtins__\", \"__cached__\", \"__doc__\", \"__file__\",\n        \"__loader__\", \"__name__\", \"__package__\", \"__path__\", \"__spec__\",\n    ])\n"),
   ("bindings/python/tree_sitter_" ++
        v.snake ++
        "/__init__.pyi",
      "from typing import Final\nfrom typing_extensions import CapsuleType\n\nHIGHLIGHTS_QUERY: Final[str] | None\n\"\"\"The syntax highlighting query for this grammar.\"\"\"\n\nINJECTIONS_QUERY: Final[str] | None\n\"\"\"The language injection query for this grammar.\"\"\"\n\nLOCALS_QUERY: Final[str] | None\n\"\"\"The local variable query for this grammar.\"\"\"\n\nTAGS_QUERY: Final[str] | None\n\"\"\"The symbol tagging query for this grammar.\"\"\"\n\ndef language() -> CapsuleType:\n    \"\"\"The tree-sitter language function for this grammar.\"\"\"\n")]

def zigFiles (v : Params) : Assoc :=
  [("build.zig",
      "const std = @import(\"std\");\n\npub fn build(b: *std.Build) !void {\n    const target = b.standardTargetOptions(.{});\n    const optimize = b.standardOptimizeOption(.{});\n\n    const shared = b.option(bool, \"build-shared\", \"Build a shared library\") orelse true;\n    const reuse_alloc = b.option(bool, \"reuse-allocator\", \"Reuse the library allocator\") orelse false;\n\n    const library_name = \"tree-sitter-" ++
        v.rawName ++
        "\";\n\n    const lib: *std.Build.Step.Compile = b.addLibrary(.{\n        .name = library_name,\n        .linkage = if (shared) .dynamic else .static,\n        .root_module = b.createModule(.{\n            .target = target,\n            .optimize = optimize,\n            .link_libc = true,\n            .pic = if (shared) true else null,\n        }),\n    });\n\n    lib.addCSourceFile(.{\n        .file = b.path(\"src/parser.c\"),\n        .flags = &.{\"-std=c11\"},\n    });\n    if (fileExists(b, \"src/scanner.c\")) {\n        lib.addCSourceFile(.{\n            .file = b.path(\"src/scanner.c\"),\n            .flags = &.{\"-std=c11\"},\n        });\n    }\n\n    if (reuse_alloc) {\n        lib.root_module.addCMacro(\"TREE_SITTER_REUSE_ALLOCATOR\", \"\");\n    }\n    if (optimize == .Debug) {\n        lib.root_module.addCMacro(\"TREE_SITTER_DEBUG\", \"\");\n    }\n\n    lib.addIncludePath(b.path(\"src\"));\n\n    b.installArtifact(lib);\n    b.installFile(\"src/node-types.json\", \"node-types.json\");\n\n    if (fileExists(b, \"queries\")) {\n        b.installDirectory(.{\n            .source_dir = b.path(\"queries\"),\n            .install_dir = .prefix,\n            .install_subdir = \"queries\",\n            .include_extensions = &.{\"scm\"},\n        });\n    }\n\n    const module = b.addModule(library_name, .{\n        .root_source_file = b.path(\"bindings/zig/root.zig\"),\n        .target = target,\n        .optimize = optimize,\n    });\n    module.linkLibrary(lib);\n\n    const tests = b.addTest(.{\n        .root_module = b.createModule(.{\n            .root_source_file = b.path(\"bindings/zig/test.zig\"),\n            .target = target,\n            .optimize = optimize,\n        }),\n    });\n    tests.root_module.addImport(library_name, module);\n\n    // HACK: fetch tree-sitter dependency only when testing this module\n    if (b.pkg_hash.len == 0) {\n        var args = try std.process.argsWithAllocator(b.allocator);\n        defer args.deinit();\n        while (args.next()) |a| {\n            if (std.mem.eql(u8, a, \"test\")) {\n                const ts_dep = b.lazyDependency(\"tree_sitter\", .{}) orelse continue;\n                tests.root_module.addImport(\"tree-sitter\", ts_dep.module(\"tree-sitter\"));\n                break;\n            }\n        }\n    }\n\n    const run_tests = b.addRunArtifact(tests);\n    const test_step = b.step(\"test\", \"Run unit tests\");\n    test_step.dependOn(&run_tests.step);\n}\n\ninline fn fileExists(b: *std.Build, filename: []const u8) bool {\n    const dir = b.build_root.handle;\n    dir.access(filename, .{}) catch return false;\n    return true;\n}\n"),
   ("build.zig.zon",
      ".{\n    .name = .tree_sitter_" ++
        v.rawName ++
        ",\n    .fingerprint = 0x" ++ crcHex ("tree_sitter_" ++ v.rawName) ++ crcHex v.rawName ++ ",\n    .version = \"" ++
        v.version ++
        "\",\n    .dependencies = .{\n        .tree_sitter = .{\n            .url = \"git+https://github.com/tree-sitter/zig-tree-sitter#b4b72c903e69998fc88e27e154a5e3cc9166551b\",\n            .hash = \"tree_sitter-0.25.0-8heIf51vAQConvVIgvm-9mVIbqh7yabZYqPXfOpS3YoG\",\n            .lazy = true,\n        },\n    },\n    .paths = .{\n        \"build.zig\",\n        \"build.zig.zon\",\n        \"bindings/zig\",\n        \"src\",\n        \"queries\",\n        \"LICENSE\",\n        \"README.md\",\n    },\n}\n"),
   ("bindings/zig/root.zig",
      "extern fn tree_sitter_" ++
        v.rawName ++
        "() callconv(.c) *const anyopaque;\n\npub fn language() *const anyopaque {\n    return tree_sitter_" ++
        v.rawName ++
        "();\n}\n"),
   ("bindings/zig/test.zig",
      "const testing = @import(\"std\").testing;\n\nconst ts = @import(\"tree-sitter\");\nconst root = @import(\"tree-sitter-" ++
        v.rawName ++
        "\");\nconst Language = ts.Language;\nconst Parser = ts.Parser;\n\ntest \"can load grammar\" {\n    const parser = Parser.create();\n    defer parser.destroy();\n\n    const lang: *const ts.Language = Language.fromRaw(root.language());\n    defer lang.destroy();\n\n    try testing.expectEqual(void{}, parser.setLanguage(lang));\n    try testing.expectEqual(lang, parser.getLanguage());\n}\n")]

def coreFiles (v : Params) : Assoc :=
  [("package.json",
      "{\n  \"name\": \"tree-sitter-" ++
        v.kebab ++
        "\",\n  \"version\": \"" ++
        v.version ++
        "\",\n  \"description\": \"" ++
        v.description ++
        "\",\n  \"type\": \"module\",\n  \"repository\": {\n    \"type\": \"git\",\n    \"url\": \"git+" ++
        v.repo ++
        ".git\"\n  },\n" ++
        v.npmFunding ++
        "  \"license\": \"" ++
        v.license ++
        "\",\n" ++
        v.npmAuthor ++
        "  \"main\": \"bindings/node\",\n  \"types\": \"bindings/node\",\n  \"keywords\": [\n    \"incremental\",\n    \"parsing\",\n    \"tree-sitter\",\n    \"" ++
        v.snake ++
        "\"\n  ],\n  \"files\": [\n    \"grammar.js\",\n    \"tree-sitter.json\",\n    \"binding.gyp\",\n    \"prebuilds/**\",\n    \"bindings/node/*\",\n    \"queries/*\",\n    \"src/**\",\n    \"*.wasm\"\n  ],\n  \"dependencies\": {\n    \"node-addon-api\": \"^8.5.0\",\n    \"node-gyp-build\": \"^4.8.4\"\n  },\n  \"devDependencies\": {\n    \"prebuildify\": \"^6.0.1\",\n    \"tree-sitter\": \"^0.25.0\",\n    \"tree-sitter-cli\": \"^0.27.0\"\n  },\n  \"peerDependencies\": {\n    \"tree-sitter\": \"^0.25.0\"\n  },\n  \"peerDependenciesMeta\": {\n    \"tree-sitter\": {\n      \"optional\": true\n    }\n  },\n  \"scripts\": {\n    \"install\": \"node-gyp-build\",\n    \"prestart\": \"tree-sitter build --wasm\",\n    \"start\": \"tree-sitter playground\",\n    \"test\": \"node --test bindings/node/*_test.js\"\n  }\n}\n"),
   ("grammar.js",
      "/**\n * @file " ++
        v.description ++
        "\n * @author " ++
        v.author ++
        "\n * @license " ++
        v.license ++
        "\n */\n\n/// <reference types=\"tree-sitter-cli/dsl\" />\n// @ts-check\n\nexport default grammar({\n  name: \"" ++
        v.snake ++
        "\",\n\n  rules: {\n    // TODO: add the actual grammar rules\n    source_file: $ => \"hello\"\n  }\n});\n"),
   (".gitignore",
      "# Rust artifacts\ntarget/\n\n# Node artifacts\nbuild/\nprebuilds/\nnode_modules/\n\n# Swift artifacts\n.build/\n\n# Go artifacts\n_obj/\n\n# Python artifacts\n.venv/\ndist/\n*.egg-info\n*.whl\n\n# C artifacts\n*.a\n*.so\n*.so.*\n*.dylib\n*.dll\n*.pc\n*.exp\n*.lib\n\n# Zig artifacts\n.zig-cache/\nzig-cache/\nzig-out/\n\n# Example dirs\n/examples/*/\n\n# Grammar volatiles\n*.wasm\n*.obj\n*.o\n\n# Archives\n*.tar.gz\n*.tgz\n*.zip\n*.jar\n"),
   (".gitattributes",
      "* text=auto eol=lf\n\n# Generated source files\nsrc/*.json linguist-generated\nsrc/parser.c linguist-generated\nsrc/tree_sitter/* linguist-generated\n\n# C bindings\nbindings/c/** linguist-generated\nCMakeLists.txt linguist-generated\nMakefile linguist-generated\n\n# Rust bindings\nbindings/rust/* linguist-generated\nCargo.toml linguist-generated\nCargo.lock linguist-generated\n\n# Node.js bindings\nbindings/node/* linguist-generated\nbinding.gyp linguist-generated\npackage.json linguist-generated\npackage-lock.json linguist-generated\n\n# Python bindings\nbindings/python/** linguist-generated\nsetup.py linguist-generated\npyproject.toml linguist-generated\n\n# Go bindings\nbindings/go/* linguist-generated\ngo.mod linguist-generated\ngo.sum linguist-generated\n\n# Swift bindings\nbindings/swift/** linguist-generated\nPackage.swift linguist-generated\nPackage.resolved linguist-generated\n\n# Zig bindings\nbindings/zig/* linguist-generated\nbuild.zig linguist-generated\nbuild.zig.zon linguist-generated\n\n# Java bindings\npom.xml linguist-generated\nbindings/java/** linguist-generated\n"),
   (".editorconfig",
      "root = true\n\n[*]\ncharset = utf-8\n\n[*.{json,toml,yml,gyp,xml}]\nindent_style = space\nindent_size = 2\n\n[*.{js,ts}]\nindent_style = space\nindent_size = 2\n\n[*.scm]\nindent_style = space\nindent_size = 2\n\n[*.{c,cc,h}]\nindent_style = space\nindent_size = 4\n\n[*.rs]\nindent_style = space\nindent_size = 4\n\n[*.{py,pyi}]\nindent_style = space\nindent_size = 4\n\n[*.swift]\nindent_style = space\nindent_size = 4\n\n[*.java]\nindent_style = space\nindent_size = 4\n\n[*.go]\nindent_style = tab\nindent_size = 8\n\n[Makefile]\nindent_style = tab\nindent_size = 8\n\n[parser.c]\nindent_size = 2\n\n[{alloc,array,parser}.h]\nindent_size = 2\n")]

def goFiles (v : Params) : Assoc :=
  [("go.mod",
      "module " ++
        v.goModule ++
        "\n\ngo 1.22\n\nrequire github.com/tree-sitter/go-tree-sitter v0.24.0\n"),
   ("bindings/go/binding_test.go",
      "package tree_sitter_" ++
        v.snake ++
        "_test\n\nimport (\n\t\"testing\"\n\n\ttree_sitter \"github.com/tree-sitter/go-tree-sitter\"\n\ttree_sitter_" ++
        v.snake ++
        " \"" ++
        v.goModule ++
        "/bindings/go\"\n)\n\nfunc TestCanLoadGrammar(t *testing.T) {\n\tlanguage := tree_sitter.NewLanguage(tree_sitter_" ++
        v.snake ++
        ".Language())\n\tif language == nil {\n\t\tt.Errorf(\"Error loading " ++
        v.title ++
        " grammar\")\n\t}\n}\n"),
   ("bindings/go/binding.go",
      "package tree_sitter_" ++
        v.snake ++
        "\n\n// #cgo CFLAGS: -std=c11 -fPIC\n// #include \"../../src/parser.c\"\n// #if __has_include(\"../../src/scanner.c\")\n// #include \"../../src/scanner.c\"\n// #endif\nimport \"C\"\n\nimport \"unsafe\"\n\n// Get the tree-sitter Language for this grammar.\nfunc Language() unsafe.Pointer {\n\treturn unsafe.Pointer(C.tree_sitter_" ++
        v.snake ++
        "())\n}\n")]

def javaFiles (v : Params) : Assoc :=
  [("pom.xml",
      "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<project xmlns=\"http://maven.apache.org/POM/4.0.0\"\n         xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\"\n         xsi:schemaLocation=\"http://maven.apache.org/POM/4.0.0\n                             http://maven.apache.org/xsd/maven-4.0.0.xsd\">\n  <modelVersion>4.0.0</modelVersion>\n  <groupId>io.github.tree-sitter</groupId>\n  <artifactId>jtreesitter-" ++
        v.kebab ++
        "</artifactId>\n  <name>JTreeSitter " ++
        v.camel ++
        "</name>\n  <version>" ++
        v.version ++
        "</version>\n  <description>" ++
        v.description ++
        "</description>\n  <url>" ++
        v.repoRaw ++
        "</url>\n  <licenses>\n    <license>\n      <name>" ++
        v.license ++
        "</name>\n      <url>https://spdx.org/licenses/" ++
        v.license ++
        ".html</url>\n    </license>\n  </licenses>\n  <developers>\n" ++
        v.developer ++
        "  </developers>\n  <scm>\n    <url>" ++
        v.repoRaw ++
        "</url>\n    <connection>scm:git:git://" ++
        v.goModule ++
        ".git</connection>\n    <developerConnection>scm:git:ssh://" ++
        v.goModule ++
        ".git</developerConnection>\n  </scm>\n  <properties>\n    <maven.compiler.release>23</maven.compiler.release>\n    <project.build.sourceEncoding>UTF-8</project.build.sourceEncoding>\n    <maven.deploy.skip>true</maven.deploy.skip>\n    <gpg.skip>true</gpg.skip>\n    <publish.auto>false</publish.auto>\n    <publish.skip>true</publish.skip>\n  </properties>\n  <dependencies>\n    <dependency>\n      <groupId>io.github.tree-sitter</groupId>\n      <artifactId>jtreesitter</artifactId>\n      <version>0.26.0</version>\n      <optional>true</optional>\n    </dependency>\n    <dependency>\n      <groupId>org.junit.jupiter</groupId>\n      <artifactId>junit-jupiter-api</artifactId>\n      <version>6.0.1</version>\n      <scope>test</scope>\n    </dependency>\n  </dependencies>\n  <build>\n    <sourceDirectory>bindings/java/main</sourceDirectory>\n    <testSourceDirectory>bindings/java/test</testSourceDirectory>\n    <plugins>\n      <plugin>\n        <artifactId>maven-surefire-plugin</artifactId>\n        <version>3.5.4</version>\n        <configuration>\n          <reportsDirectory>\n            ${project.build.directory}/reports/surefire\n          </reportsDirectory>\n          <argLine>--enable-native-access=ALL-UNNAMED</argLine>\n        </configuration>\n      </plugin>\n      <plugin>\n        <artifactId>maven-javadoc-plugin</artifactId>\n        <version>3.12.0</version>\n        <executions>\n          <execution>\n            <goals>\n              <goal>jar</goal>\n            </goals>\n          </execution>\n        </executions>\n        <configuration>\n          <show>public</show>\n          <nohelp>true</nohelp>\n          <noqualifier>true</noqualifier>\n          <doclint>all,-missing</doclint>\n        </configuration>\n      </plugin>\n      <plugin>\n        <artifactId>maven-source-plugin</artifactId>\n        <version>3.3.1</version>\n        <executions>\n          <execution>\n            <goals>\n              <goal>jar-no-fork</goal>\n            </goals>\n          </execution>\n        </executions>\n      </plugin>\n      <plugin>\n        <artifactId>maven-gpg-plugin</artifactId>\n        <version>3.2.8</version>\n        <executions>\n          <execution>\n            <phase>verify</phase>\n            <goals>\n              <goal>sign</goal>\n            </goals>\n            <configuration>\n              <bestPractices>true</bestPractices>\n              <gpgArguments>\n                <arg>--no-tty</arg>\n                <arg>--pinentry-mode</arg>\n                <arg>loopback</arg>\n              </gpgArguments>\n            </configuration>\n          </execution>\n        </executions>\n      </plugin>\n      <plugin>\n        <groupId>io.github.mavenplugins</groupId>\n        <artifactId>central-publishing-maven-plugin</artifactId>\n        <version>1.1.1</version>\n        <executions>\n          <execution>\n            <phase>deploy</phase>\n            <goals>\n              <goal>publish</goal>\n            </goals>\n            <configuration>\n              <waitUntil>validated</waitUntil>\n              <autoPublish>${publish.auto}</autoPublish>\n              <skipPublishing>${publish.skip}</skipPublishing>\n              <outputFilename>${project.artifactId}-${project.version}.zip</outputFilename>\n              <deploymentName>${project.artifactId}-${project.version}.zip</deploymentName>\n            </configuration>\n          </execution>\n        </executions>\n        <extensions>true</extensions>\n      </plugin>\n    </plugins>\n  </build>\n  <profiles>\n    <profile>\n      <id>ci</id>\n      <activation>\n        <property>\n          <name>env.CI</name>\n          <value>true</value>\n        </property>\n      </activation>\n      <properties>\n        <gpg.skip>false</gpg.skip>\n        <publish.auto>true</publish.auto>\n        <publish.skip>false</publish.skip>\n      </properties>\n    </profile>\n  </profiles>\n</project>\n"),
   ("bindings/java/test/TreeSitter" ++
        v.pascal ++
        "Test.java",
      "import io.github.treesitter.jtreesitter.Language;\nimport io.github.treesitter.jtreesitter." ++
        v.flat ++
        ".TreeSitter" ++
        v.pascal ++
        ";\nimport org.junit.jupiter.api.Test;\n\nimport static org.junit.jupiter.api.Assertions.assertDoesNotThrow;\n\npublic class TreeSitter" ++
        v.pascal ++
        "Test {\n    @Test\n    public void testCanLoadLanguage() {\n        assertDoesNotThrow(() -> new Language(TreeSitter" ++
        v.pascal ++
        ".language()));\n    }\n}\n")]

def nodeFiles (v : Params) : Assoc :=
  [("binding.gyp",
      "{\n  \"targets\": [\n    {\n      \"target_name\": \"tree_sitter_" ++
        v.rawName ++
        "_binding\",\n      \"dependencies\": [\n        \"<!(node -p \\\"require('node-addon-api').targets\\\"):node_addon_api_except\",\n      ],\n      \"include_dirs\": [\n        \"src\",\n      ],\n      \"sources\": [\n        \"bindings/node/binding.cc\",\n        \"src/parser.c\",\n      ],\n      \"variables\": {\n        \"has_scanner\": \"<!(node -p \\\"fs.existsSync('src/scanner.c')\\\")\"\n      },\n      \"conditions\": [\n        [\"has_scanner=='true'\", {\n          \"sources+\": [\"src/scanner.c\"],\n        }],\n        [\"OS!='win'\", {\n          \"cflags_c\": [\n            \"-std=c11\",\n          ],\n        }, { # OS == \"win\"\n          \"cflags_c\": [\n            \"/std:c11\",\n            \"/utf-8\",\n          ],\n        }],\n      ],\n    }\n  ]\n}\n"),
   ("bindings/node/index.js",
      "import { readFileSync } from \"node:fs\";\nimport { fileURLToPath } from \"node:url\";\n\nconst root = fileURLToPath(new URL(\"../..\", import.meta.url));\n\nconst binding = typeof process.versions.bun === \"string\"\n  // Support `bun build --compile` by being statically analyzable enough to find the .node file at build-time\n  ? await import(`${root}/prebuilds/${process.platform}-${process.arch}/tree-sitter-" ++
        v.kebab ++
        ".node`)\n  : (await import(\"node-gyp-build\")).default(root);\n\ntry {\n  const nodeTypes = await import(`${root}/src/node-types.json`, { with: { type: \"json\" } });\n  binding.nodeTypeInfo = nodeTypes.default;\n} catch { }\n\nconst queries = [\n  [\"HIGHLIGHTS_QUERY\", `${root}/queries/highlights.scm`],\n  [\"INJECTIONS_QUERY\", `${root}/queries/injections.scm`],\n  [\"LOCALS_QUERY\", `${root}/queries/locals.scm`],\n  [\"TAGS_QUERY\", `${root}/queries/tags.scm`],\n];\n\nfor (const [prop, path] of queries) {\n  Object.defineProperty(binding, prop, {\n    configurable: true,\n    enumerable: true,\n    get() {\n      delete binding[prop];\n      try {\n        binding[prop] = readFileSync(path, \"utf8\");\n      } catch { }\n      return binding[prop];\n    }\n  });\n}\n\nexport default binding;\n"),
   ("bindings/node/binding_test.js",
      "import assert from \"node:assert\";\nimport { test } from \"node:test\";\nimport Parser from \"tree-sitter\";\n\ntest(\"can load grammar\", () => {\n  const parser = new Parser();\n  assert.doesNotReject(async () => {\n    const { default: language } = await import(\"./index.js\");\n    parser.setLanguage(language);\n  });\n});\n"),
   ("bindings/node/index.d.ts",
      "type BaseNode = {\n  type: string;\n  named: boolean;\n};\n\ntype ChildNode = {\n  multiple: boolean;\n  required: boolean;\n  types: BaseNode[];\n};\n\ntype NodeInfo =\n  | (BaseNode & {\n      subtypes: BaseNode[];\n    })\n  | (BaseNode & {\n      fields: { [name: string]: ChildNode };\n      children: ChildNode[];\n    });\n\n/**\n * The tree-sitter language object for this grammar.\n *\n * @see {@linkcode https://tree-sitter.github.io/node-tree-sitter/interfaces/Parser.Language.html Parser.Language}\n *\n * @example\n * import Parser from \"tree-sitter\";\n * import " ++
        v.camel ++
        " from \"tree-sitter-" ++
        v.kebab ++
        "\";\n *\n * const parser = new Parser();\n * parser.setLanguage(" ++
        v.camel ++
        ");\n */\ndeclare const binding: {\n  /**\n   * The inner language object.\n   * @private\n   */\n  language: unknown;\n\n  /**\n   * The content of the `node-types.json` file for this grammar.\n   *\n   * @see {@linkplain https://tree-sitter.github.io/tree-sitter/using-parsers/6-static-node-types Static Node Types}\n   */\n  nodeTypeInfo: NodeInfo[];\n\n  /** The syntax highlighting query for this grammar. */\n  HIGHLIGHTS_QUERY?: string;\n\n  /** The language injection query for this grammar. */\n  INJECTIONS_QUERY?: string;\n\n  /** The local variable query for this grammar. */\n  LOCALS_QUERY?: string;\n\n  /** The symbol tagging query for this grammar. */\n  TAGS_QUERY?: string;\n};\n\nexport default binding;\n"),
   ("bindings/node/binding.cc",
      "#include <napi.h>\n\ntypedef struct TSLanguage TSLanguage;\n\nextern \"C\" TSLanguage *tree_sitter_" ++
        v.rawName ++
        "();\n\n// \"tree-sitter\", \"language\" hashed with BLAKE2\nconst napi_type_tag LANGUAGE_TYPE_TAG = {\n    0x8AF2E5212AD58ABF, 0xD5006CAD83ABBA16\n};\n\nNapi::Object Init(Napi::Env env, Napi::Object exports) {\n    auto language = Napi::External<TSLanguage>::New(env, tree_sitter_" ++
        v.rawName ++
        "());\n    language.TypeTag(&LANGUAGE_TYPE_TAG);\n    exports[\"language\"] = language;\n    return exports;\n}\n\nNODE_API_MODULE(tree_sitter_" ++
        v.rawName ++
        "_binding, Init)\n")]

def swiftFiles (v : Params) : Assoc :=
  [("Package.swift",
      "// swift-tools-version:5.3\n\nimport Foundation\nimport PackageDescription\n\nvar sources = [\"src/parser.c\"]\nif FileManager.default.fileExists(atPath: \"src/scanner.c\") {\n    sources.append(\"src/scanner.c\")\n}\n\nlet package = Package(\n    name: \"TreeSitter" ++
        v.pascal ++
        "\",\n    products: [\n        .library(name: \"TreeSitter" ++
        v.pascal ++
        "\", targets: [\"TreeSitter" ++
        v.pascal ++
        "\"]),\n    ],\n    dependencies: [\n        .package(name: \"SwiftTreeSitter\", url: \"https://github.com/tree-sitter/swift-tree-sitter\", from: \"0.9.0\"),\n    ],\n    targets: [\n        .target(\n            name: \"TreeSitter" ++
        v.pascal ++
        "\",\n            dependencies: [],\n            path: \".\",\n            sources: sources,\n            resources: [\n                .copy(\"queries\")\n            ],\n            publicHeadersPath: \"bindings/swift\",\n            cSettings: [.headerSearchPath(\"src\")]\n        ),\n        .testTarget(\n            name: \"TreeSitter" ++
        v.pascal ++
        "Tests\",\n            dependencies: [\n                \"SwiftTreeSitter\",\n                \"TreeSitter" ++
        v.pascal ++
        "\",\n            ],\n            path: \"bindings/swift/TreeSitter" ++
        v.pascal ++
        "Tests\"\n        )\n    ],\n    cLanguageStandard: .c11\n)\n"),
   ("bindings/swift/TreeSitter" ++
        v.pascal ++
        "Tests/TreeSitter" ++
        v.pascal ++
        "Tests.swift",
      "import XCTest\nimport SwiftTreeSitter\nimport TreeSitter" ++
        v.pascal ++
        "\n\nfinal class TreeSitter" ++
        v.pascal ++
        "Tests: XCTestCase {\n    func testCanLoadGrammar() throws {\n        let parser = Parser()\n        let language = Language(language: tree_sitter_" ++
        v.snake ++
        "())\n        XCTAssertNoThrow(try parser.setLanguage(language),\n                         \"Error loading " ++
        v.title ++
        " grammar\")\n    }\n}\n"),
   ("bindings/swift/TreeSitter" ++
        v.pascal ++
        "/" ++
        v.rawName ++
        ".h",
      "#ifndef TREE_SITTER_" ++
        v.upper ++
        "_H_\n#define TREE_SITTER_" ++
        v.upper ++
        "_H_\n\ntypedef struct TSLanguage TSLanguage;\n\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\nconst TSLanguage *tree_sitter_" ++
        v.rawName ++
        "(void);\n\n#ifdef __cplusplus\n}\n#endif\n\n#endif // TREE_SITTER_" ++
        v.upper ++
        "_H_\n")]

def cFiles (v : Params) : Assoc :=
  [("Makefile",
      "LANGUAGE_NAME := tree-sitter-" ++
        v.kebab ++
        "\nHOMEPAGE_URL := " ++
        v.repoRaw ++
        "\nVERSION := " ++
        v.version ++
        "\n\n# repository\nSRC_DIR := src\n\nTS ?= tree-sitter\n\n# install directory layout\nPREFIX ?= /usr/local\nDATADIR ?= $(PREFIX)/share\nINCLUDEDIR ?= $(PREFIX)/include\nLIBDIR ?= $(PREFIX)/lib\nBINDIR ?= $(PREFIX)/bin\nPCLIBDIR ?= $(LIBDIR)/pkgconfig\n\n# source/object files\nPARSER := $(SRC_DIR)/parser.c\nEXTRAS := $(filter-out $(PARSER),$(wildcard $(SRC_DIR)/*.c))\nOBJS := $(patsubst %.c,%.o,$(PARSER) $(EXTRAS))\n\n# flags\nARFLAGS ?= rcs\noverride CFLAGS += -I$(SRC_DIR) -std=c11 -fPIC\n\n# ABI versioning\nSONAME_MAJOR = $(shell sed -n 's/\\#define LANGUAGE_VERSION //p' $(PARSER))\nSONAME_MINOR = $(word 1,$(subst ., ,$(VERSION)))\n\n# OS-specific bits\nMACHINE := $(shell $(CC) -dumpmachine)\n\nifneq ($(findstring darwin,$(MACHINE)),)\n\tSOEXT = dylib\n\tSOEXTVER_MAJOR = $(SONAME_MAJOR).$(SOEXT)\n\tSOEXTVER = $(SONAME_MAJOR).$(SONAME_MINOR).$(SOEXT)\n\tLINKSHARED = -dynamiclib -Wl,-install_name,$(LIBDIR)/lib$(LANGUAGE_NAME).$(SOEXTVER),-rpath,@executable_path/../Frameworks\nelse ifneq ($(findstring mingw32,$(MACHINE)),)\n\tSOEXT = dll\n\tLINKSHARED += -s -shared -Wl,--out-implib,lib$(LANGUAGE_NAME).dll.a\nelse\n\tSOEXT = so\n\tSOEXTVER_MAJOR = $(SOEXT).$(SONAME_MAJOR)\n\tSOEXTVER = $(SOEXT).$(SONAME_MAJOR).$(SONAME_MINOR)\n\tLINKSHARED = -shared -Wl,-soname,lib$(LANGUAGE_NAME).$(SOEXTVER)\nifneq ($(filter $(shell uname),FreeBSD NetBSD DragonFly),)\n\tPCLIBDIR := $(PREFIX)/libdata/pkgconfig\nendif\nendif\n\nall: lib$(LANGUAGE_NAME).a lib$(LANGUAGE_NAME).$(SOEXT) $(LANGUAGE_NAME).pc\n\nlib$(LANGUAGE_NAME).a: $(OBJS)\n\t$(AR) $(ARFLAGS) $@ $^\n\nlib$(LANGUAGE_NAME).$(SOEXT): $(OBJS)\n\t$(CC) $(LDFLAGS) $(LINKSHARED) $^ $(LDLIBS) -o $@\nifneq ($(STRIP),)\n\t$(STRIP) $@\nendif\n\nifneq ($(findstring mingw32,$(MACHINE)),)\nlib$(LANGUAGE_NAME).dll.a: lib$(LANGUAGE_NAME).$(SOEXT)\nendif\n\n$(LANGUAGE_NAME).pc: bindings/c/$(LANGUAGE_NAME).pc.in\n\tsed -e 's|@PROJECT_VERSION@|$(VERSION)|' \\\n\t\t-e 's|@CMAKE_INSTALL_LIBDIR@|$(LIBDIR:$(PREFIX)/%=%)|' \\\n\t\t-e 's|@CMAKE_INSTALL_INCLUDEDIR@|$(INCLUDEDIR:$(PREFIX)/%=%)|' \\\n\t\t-e 's|@PROJECT_DESCRIPTION@|$(DESCRIPTION)|' \\\n\t\t-e 's|@PROJECT_HOMEPAGE_URL@|$(HOMEPAGE_URL)|' \\\n\t\t-e 's|@CMAKE_INSTALL_PREFIX@|$(PREFIX)|' $< > $@\n\n$(SRC_DIR)/grammar.json: grammar.js\n\t$(TS) generate --no-parser $^\n\n$(PARSER): $(SRC_DIR)/grammar.json\n\t$(TS) generate $^\n\ninstall: all\n\tinstall -d '$(DESTDIR)$(DATADIR)'/tree-sitter/queries/" ++
        v.kebab ++
        " '$(DESTDIR)$(INCLUDEDIR)'/tree_sitter '$(DESTDIR)$(PCLIBDIR)' '$(DESTDIR)$(LIBDIR)'\n\tinstall -m644 bindings/c/tree_sitter/$(LANGUAGE_NAME).h '$(DESTDIR)$(INCLUDEDIR)'/tree_sitter/$(LANGUAGE_NAME).h\n\tinstall -m644 $(LANGUAGE_NAME).pc '$(DESTDIR)$(PCLIBDIR)'/$(LANGUAGE_NAME).pc\n\tinstall -m644 lib$(LANGUAGE_NAME).a '$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).a\n\tinstall -m755 lib$(LANGUAGE_NAME).$(SOEXT) '$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).$(SOEXTVER)\nifneq ($(findstring mingw32,$(MACHINE)),)\n\tinstall -d '$(DESTDIR)$(BINDIR)'\n\tinstall -m755 lib$(LANGUAGE_NAME).dll '$(DESTDIR)$(BINDIR)'/lib$(LANGUAGE_NAME).dll\n\tinstall -m755 lib$(LANGUAGE_NAME).dll.a '$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).dll.a\nelse\n\tinstall -m755 lib$(LANGUAGE_NAME).$(SOEXT) '$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).$(SOEXTVER)\n\tcd '$(DESTDIR)$(LIBDIR)' && ln -sf lib$(LANGUAGE_NAME).$(SOEXTVER) lib$(LANGUAGE_NAME).$(SOEXTVER_MAJOR)\n\tcd '$(DESTDIR)$(LIBDIR)' && ln -sf lib$(LANGUAGE_NAME).$(SOEXTVER_MAJOR) lib$(LANGUAGE_NAME).$(SOEXT)\nendif\nifneq ($(wildcard queries/*.scm),)\n\tinstall -m644 queries/*.scm '$(DESTDIR)$(DATADIR)'/tree-sitter/queries/" ++
        v.kebab ++
        "\nendif\n\nuninstall:\n\t$(RM) '$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).a \\\n\t\t'$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).$(SOEXTVER) \\\n\t\t'$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).$(SOEXTVER_MAJOR) \\\n\t\t'$(DESTDIR)$(LIBDIR)'/lib$(LANGUAGE_NAME).$(SOEXT) \\\n\t\t'$(DESTDIR)$(INCLUDEDIR)'/tree_sitter/$(LANGUAGE_NAME).h \\\n\t\t'$(DESTDIR)$(PCLIBDIR)'/$(LANGUAGE_NAME).pc\n\t$(RM) -r '$(DESTDIR)$(DATADIR)'/tree-sitter/queries/" ++
        v.kebab ++
        "\n\nclean:\n\t$(RM) $(OBJS) $(LANGUAGE_NAME).pc lib$(LANGUAGE_NAME).a lib$(LANGUAGE_NAME).$(SOEXT) lib$(LANGUAGE_NAME).dll.a\n\ntest:\n\t$(TS) test\n\n.PHONY: all install uninstall clean test\n"),
   ("CMakeLists.txt",
      "cmake_minimum_required(VERSION 3.13)\n\nproject(tree-sitter-" ++
        v.kebab ++
        "\n        VERSION \"" ++
        v.version ++
        "\"\n        DESCRIPTION \"" ++
        v.description ++
        "\"\n        HOMEPAGE_URL \"" ++
        v.repoRaw ++
        "\"\n        LANGUAGES C)\n\noption(BUILD_SHARED_LIBS \"Build using shared libraries\" ON)\noption(TREE_SITTER_REUSE_ALLOCATOR \"Reuse the library allocator\" OFF)\n\nset(TREE_SITTER_ABI_VERSION 15 CACHE STRING \"Tree-sitter ABI version\")\nif(NOT ${TREE_SITTER_ABI_VERSION} MATCHES \"^[0-9]+$\")\n    unset(TREE_SITTER_ABI_VERSION CACHE)\n    message(FATAL_ERROR \"TREE_SITTER_ABI_VERSION must be an integer\")\nendif()\n\ninclude(GNUInstallDirs)\n\nfind_program(TREE_SITTER_CLI tree-sitter DOC \"Tree-sitter CLI\" REQUIRED)\n\nadd_custom_command(OUTPUT \"${CMAKE_CURRENT_SOURCE_DIR}/src/grammar.json\"\n                          \"${CMAKE_CURRENT_SOURCE_DIR}/src/node-types.json\"\n                   DEPENDS \"${CMAKE_CURRENT_SOURCE_DIR}/grammar.js\"\n                   COMMAND \"${TREE_SITTER_CLI}\" generate grammar.js --no-parser\n                   WORKING_DIRECTORY \"${CMAKE_CURRENT_SOURCE_DIR}\"\n                   COMMENT \"Generating grammar.json\")\n\nadd_custom_command(OUTPUT \"${CMAKE_CURRENT_SOURCE_DIR}/src/parser.c\"\n                   BYPRODUCTS \"${CMAKE_CURRENT_SOURCE_DIR}/src/tree_sitter/parser.h\"\n                              \"${CMAKE_CURRENT_SOURCE_DIR}/src/tree_sitter/alloc.h\"\n                              \"${CMAKE_CURRENT_SOURCE_DIR}/src/tree_sitter/array.h\"\n                   DEPENDS \"${CMAKE_CURRENT_SOURCE_DIR}/src/grammar.json\"\n                   COMMAND \"${TREE_SITTER_CLI}\" generate src/grammar.json\n                            --abi=${TREE_SITTER_ABI_VERSION}\n                   WORKING_DIRECTORY \"${CMAKE_CURRENT_SOURCE_DIR}\"\n                   COMMENT \"Generating parser.c\")\n\nadd_library(tree-sitter-" ++
        v.kebab ++
        " src/parser.c)\nif(EXISTS ${CMAKE_CURRENT_SOURCE_DIR}/src/scanner.c)\n  target_sources(tree-sitter-" ++
        v.kebab ++
        " PRIVATE src/scanner.c)\nendif()\ntarget_include_directories(tree-sitter-" ++
        v.kebab ++
        "\n                           PRIVATE src\n                           INTERFACE $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/bindings/c>\n                                     $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>)\n\ntarget_compile_definitions(tree-sitter-" ++
        v.kebab ++
        " PRIVATE\n                           $<$<BOOL:${TREE_SITTER_REUSE_ALLOCATOR}>:TREE_SITTER_REUSE_ALLOCATOR>\n                           $<$<CONFIG:Debug>:TREE_SITTER_DEBUG>)\n\nset_target_properties(tree-sitter-" ++
        v.kebab ++
        "\n                      PROPERTIES\n                      C_STANDARD 11\n                      POSITION_INDEPENDENT_CODE ON\n                      SOVERSION \"${TREE_SITTER_ABI_VERSION}.${PROJECT_VERSION_MAJOR}\"\n                      DEFINE_SYMBOL \"\")\n\nconfigure_file(bindings/c/tree-sitter-" ++
        v.kebab ++
        ".pc.in\n               \"${CMAKE_CURRENT_BINARY_DIR}/tree-sitter-" ++
        v.kebab ++
        ".pc\" @ONLY)\n\ninstall(DIRECTORY \"${CMAKE_CURRENT_SOURCE_DIR}/bindings/c/tree_sitter\"\n        DESTINATION \"${CMAKE_INSTALL_INCLUDEDIR}\"\n        FILES_MATCHING PATTERN \"*.h\")\ninstall(FILES \"${CMAKE_CURRENT_BINARY_DIR}/tree-sitter-" ++
        v.kebab ++
        ".pc\"\n        DESTINATION \"${CMAKE_INSTALL_LIBDIR}/pkgconfig\")\ninstall(TARGETS tree-sitter-" ++
        v.kebab ++
        "\n        LIBRARY DESTINATION \"${CMAKE_INSTALL_LIBDIR}\")\n\nfile(GLOB QUERIES queries/*.scm)\ninstall(FILES ${QUERIES}\n        DESTINATION \"${CMAKE_INSTALL_DATADIR}/tree-sitter/queries/" ++
        v.kebab ++
        "\")\n\nadd_custom_target(ts-test \"${TREE_SITTER_CLI}\" test\n                  WORKING_DIRECTORY \"${CMAKE_CURRENT_SOURCE_DIR}\"\n                  COMMENT \"tree-sitter test\")\n"),
   ("bindings/c/tree-sitter-" ++
        v.kebab ++
        ".pc.in",
      "prefix=@CMAKE_INSTALL_PREFIX@\nlibdir=${prefix}/@CMAKE_INSTALL_LIBDIR@\nincludedir=${prefix}/@CMAKE_INSTALL_INCLUDEDIR@\n\nName: tree-sitter-" ++
        v.rawName ++
        "\nDescription: @PROJECT_DESCRIPTION@\nURL: @PROJECT_HOMEPAGE_URL@\nVersion: @PROJECT_VERSION@\nLibs: -L${libdir} -ltree-sitter-" ++
        v.rawName ++
        "\nCflags: -I${includedir}\n"),
   ("bindings/c/tree_sitter/tree-sitter-" ++
        v.kebab ++
        ".h",
      "#ifndef TREE_SITTER_" ++
        v.upper ++
        "_H_\n#define TREE_SITTER_" ++
        v.upper ++
        "_H_\n\ntypedef struct TSLanguage TSLanguage;\n\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\nconst TSLanguage *tree_sitter_" ++
        v.rawName ++
        "(void);\n\n#ifdef __cplusplus\n}\n#endif\n\n#endif // TREE_SITTER_" ++
        v.upper ++
        "_H_\n")]

def rustFiles (v : Params) : Assoc :=
  [("Cargo.toml",
      "[package]\nauthors      = [ \"" ++
        v.author ++
        "\" ]\nautoexamples = false\ncategories   = [ \"parser-implementations\", \"parsing\", \"text-editors\" ]\ndescription  = \"" ++
        v.description ++
        "\"\nedition      = \"2024\"\nkeywords     = [ \"incremental\", \"parsing\", \"tree-sitter\", \"" ++
        v.kebab ++
        "\" ]\nlicense      = \"" ++
        v.license ++
        "\"\nname         = \"tree-sitter-" ++
        v.kebab ++
        "\"\nreadme       = \"README.md\"\nrepository   = \"" ++
        v.repo ++
        "\"\nversion      = \"" ++
        v.version ++
        "\"\n\nbuild   = \"bindings/rust/build.rs\"\ninclude = [ \"bindings/rust/*\", \"grammar.js\", \"queries/*\", \"src/*\", \"tree-sitter.json\", \"/LICENSE\" ]\n\n[lib]\npath = \"bindings/rust/lib.rs\"\n\n[dependencies]\ntree-sitter-language = \"0.1\"\n\n[build-dependencies]\ncc = \"1.2\"\n\n[dev-dependencies]\ntree-sitter = \"0.27.0\"\n"),
   ("bindings/rust/build.rs",
      "fn main() {\n    let src_dir = std::path::Path::new(\"src\");\n\n    let mut c_config = cc::Build::new();\n    c_config.std(\"c11\").include(src_dir);\n\n    #[cfg(target_env = \"msvc\")]\n    c_config.flag(\"-utf-8\");\n\n    if std::env::var(\"TARGET\").unwrap() == \"wasm32-unknown-unknown\" {\n        let Ok(wasm_headers) = std::env::var(\"DEP_TREE_SITTER_LANGUAGE_WASM_HEADERS\") else {\n            panic!(\"Environment variable DEP_TREE_SITTER_LANGUAGE_WASM_HEADERS must be set by the language crate\");\n        };\n        let Ok(wasm_src) =\n            std::env::var(\"DEP_TREE_SITTER_LANGUAGE_WASM_SRC\").map(std::path::PathBuf::from)\n        else {\n            panic!(\"Environment variable DEP_TREE_SITTER_LANGUAGE_WASM_SRC must be set by the language crate\");\n        };\n\n        c_config.include(&wasm_headers);\n        c_config.files([\n            wasm_src.join(\"stdio.c\"),\n            wasm_src.join(\"stdlib.c\"),\n            wasm_src.join(\"string.c\"),\n        ]);\n    }\n\n    let parser_path = src_dir.join(\"parser.c\");\n    c_config.file(&parser_path);\n    println!(\"cargo:rerun-if-changed={}\", parser_path.to_str().unwrap());\n\n    let scanner_path = src_dir.join(\"scanner.c\");\n    if scanner_path.exists() {\n        c_config.file(&scanner_path);\n        println!(\"cargo:rerun-if-changed={}\", scanner_path.to_str().unwrap());\n    }\n\n    c_config.compile(\"tree-sitter-" ++
        v.kebab ++
        "\");\n\n    println!(\"cargo:rustc-check-cfg=cfg(with_highlights_query)\");\n    if !\"queries/highlights.scm\".is_empty() && std::path::Path::new(\"queries/highlights.scm\").exists() {\n        println!(\"cargo:rustc-cfg=with_highlights_query\");\n    }\n    println!(\"cargo:rustc-check-cfg=cfg(with_injections_query)\");\n    if !\"queries/injections.scm\".is_empty() && std::path::Path::new(\"queries/injections.scm\").exists() {\n        println!(\"cargo:rustc-cfg=with_injections_query\");\n    }\n    println!(\"cargo:rustc-check-cfg=cfg(with_locals_query)\");\n    if !\"queries/locals.scm\".is_empty() && std::path::Path::new(\"queries/locals.scm\").exists() {\n        println!(\"cargo:rustc-cfg=with_locals_query\");\n    }\n    println!(\"cargo:rustc-check-cfg=cfg(with_tags_query)\");\n    if !\"queries/tags.scm\".is_empty() && std::path::Path::new(\"queries/tags.scm\").exists() {\n        println!(\"cargo:rustc-cfg=with_tags_query\");\n    }\n}\n"),
   ("bindings/rust/lib.rs",
      "//! This crate provides " ++
        v.title ++
        " language support for the [tree-sitter] parsing library.\n//!\n//! Typically, you will use the [`LANGUAGE`] constant to add this language to a\n//! tree-sitter [`Parser`], and then use the parser to parse some code:\n//!\n//! ```\n//! let code = r#\"\n//! \"#;\n//! let mut parser = tree_sitter::Parser::new();\n//! let language = tree_sitter_" ++
        v.rawName ++
        "::LANGUAGE;\n//! parser\n//!     .set_language(&language.into())\n//!     .expect(\"Error loading " ++
        v.title ++
        " parser\");\n//! let tree = parser.parse(code, None).unwrap();\n//! assert!(!tree.root_node().has_error());\n//! ```\n//!\n//! [`Parser`]: https://docs.rs/tree-sitter/0.27.0/tree_sitter/struct.Parser.html\n//! [tree-sitter]: https://tree-sitter.github.io/\n\nuse tree_sitter_language::LanguageFn;\n\nunsafe extern \"C\" {\n    fn tree_sitter_" ++
        v.rawName ++
        "() -> *const ();\n}\n\n/// The tree-sitter [`LanguageFn`] for this grammar.\npub const LANGUAGE: LanguageFn = unsafe { LanguageFn::from_raw(tree_sitter_" ++
        v.rawName ++
        ") };\n\n/// The content of the [`node-types.json`] file for this grammar.\n///\n/// [`node-types.json`]: https://tree-sitter.github.io/tree-sitter/using-parsers/6-static-node-types\npub const NODE_TYPES: &str = include_str!(\"../../src/node-types.json\");\n\n#[cfg(with_highlights_query)]\n/// The syntax highlighting query for this grammar.\npub const HIGHLIGHTS_QUERY: &str = include_str!(\"../../queries/highlights.scm\");\n\n#[cfg(with_injections_query)]\n/// The language injection query for this grammar.\npub const INJECTIONS_QUERY: &str = include_str!(\"../../queries/injections.scm\");\n\n#[cfg(with_locals_query)]\n/// The local variable query for this grammar.\npub const LOCALS_QUERY: &str = include_str!(\"../../queries/locals.scm\");\n\n#[cfg(with_tags_query)]\n/// The symbol tagging query for this grammar.\npub const TAGS_QUERY: &str = include_str!(\"../../queries/tags.scm\");\n\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn test_can_load_grammar() {\n        let mut parser = tree_sitter::Parser::new();\n        parser\n            .set_language(&super::LANGUAGE.into())\n            .expect(\"Error loading " ++
        v.title ++
        " parser\");\n    }\n}\n")]

def targets : List (String × (Params → Assoc)) :=
  [("core", coreFiles),
   ("rust", rustFiles),
   ("node", nodeFiles),
   ("c", cFiles),
   ("go", goFiles),
   ("python", pythonFiles),
   ("swift", swiftFiles),
   ("java", javaFiles),
   ("zig", zigFiles)]

-- Config fields in serialization order. Array types start with '['.
def schema : String → Assoc
  | "TreeSitterJSON" => [("$schema","str"), ("grammars","[Grammar"), ("metadata","Metadata"), ("bindings","Bindings")]
  | "Grammar" => [("name","str"), ("camelcase","str"), ("title","str"), ("scope","str"),
    ("path","str"), ("external-files","[str"), ("file-types","[str"), ("highlights","paths"),
    ("injections","paths"), ("locals","paths"), ("tags","paths"), ("injection-regex","str"),
    ("first-line-regex","str"), ("content-regex","str"), ("class-name","str")]
  | "Metadata" => [("version","ver"), ("license","str"), ("description","str"),
    ("authors","[Author"), ("links","Links")]
  | "Author" => [("name","str"), ("email","str"), ("url","str")]
  | "Links" => [("repository","str"), ("funding","str")]
  | "Bindings" => ["c","go","java","node","python","rust","swift","zig"].map (·, "bool")
  | _ => []

def required : String → List String
  | "TreeSitterJSON" => ["grammars","metadata"]
  | "Grammar" => ["name","scope"]
  | "Metadata" => ["version"]
  | "Author" => ["name"]
  | "Links" => ["repository"]
  | _ => []

def bindings (j : J) : J := .obj ((schema "Bindings").map fun (k,_) =>
  (k, (j.fields.lookup k).getD (.bool (k != "java" && k != "zig"))))

def normalize (kind : String) (j : J) : J :=
  let j := match kind with
    | "TreeSitterJSON" =>
      (j.set "$schema" (.str (j.string "$schema" "https://tree-sitter.github.io/tree-sitter/assets/schemas/config.schema.json"))).set
        "bindings" (bindings (j.get "bindings"))
    | "Grammar" => j.set "file-types" (j.get "file-types")
    | _ => j
  .obj ((schema kind).filterMap fun (k,_) => (j.fields.lookup k).map (k, ·))

def loc (src rest : Chars) (msg : String) : String :=
  let lines := (String.ofList (src.take (src.length - rest.length))).splitOn "\n"
  msg ++ " at line " ++ toString lines.length ++ " column " ++
    toString (lines.getLast?.getD "").utf8ByteSize

def versionError (v : String) : Option String := Id.run do
  if v.isEmpty then return some "empty string, expected a semver version"
  let mut xs := v.toList
  for part in ["major","minor","patch"] do
    let ds := xs.takeWhile Char.isDigit
    let why := part ++ " version number"
    if ds.isEmpty then
      return some ((match xs with
        | [] => "unexpected end of input"
        | c::_ => "unexpected character '" ++ String.singleton c ++ "'") ++ " while parsing " ++ why)
    if ds.head? == some '0' && ds.length > 1 then return some ("invalid leading zero in " ++ why)
    xs := xs.drop ds.length
    match xs with
    | [] => if part != "patch" then return some ("unexpected end of input while parsing " ++ why)
    | c::ys =>
      if part == "patch" && (c == '-' || c == '+') then return none
      if part == "patch" || c != '.' then
        return some ("unexpected character '" ++ String.singleton c ++ "' after " ++ why)
      xs := ys
  return none

def typeName : J → String
  | .null => "null"
  | .bool v => "boolean " ++ "\x60" ++ toString v ++ "\x60"
  | .num v => "integer " ++ "\x60" ++ v ++ "\x60"
  | .str s => "string " ++ quote s
  | .arr _ => "sequence"
  | .obj _ => "map"

def fieldMsg (msg k : String) := msg ++ " field \x60" ++ k ++ "\x60"

-- Decode while retaining the original suffix for byte-accurate diagnostics.
def decode (src : Chars) : Nat → String → Chars → Except String (J × Chars)
  | 0, _, xs => .error (loc src xs "recursion limit exceeded")
  | fuel+1, kind, xs => do
    let obj := !(schema kind).isEmpty
    let arr := kind.startsWith "[" || kind == "paths"
    if (obj && xs.head? == some '{') || (arr && xs.head? == some '[') then
      let mut rest := skipWS (xs.drop 1)
      let mut members : List (String × J) := []
      let close := if obj then '}' else ']'
      for _ in [:xs.length] do
        if rest.head? == some close then break
        if !members.isEmpty then
          if rest.head? != some ',' then
            throw (loc src (rest.drop 1) (if obj then "expected \x60,\x60 or \x60}\x60" else "expected \x60,\x60 or \x60]\x60"))
          rest := skipWS (rest.drop 1)
          if rest.head? == some close then throw (loc src (rest.drop 1) "trailing comma")
        let mut key := ""
        let mut ty := if kind == "paths" then "str" else (kind.drop 1).toString
        if obj then
          if rest.isEmpty then throw (loc src rest "EOF while parsing an object")
          let '"'::ks := rest | throw (loc src (rest.drop 1) "key must be a string")
          let some (k,tail) := parseString "" ks | throw (loc src [] "EOF while parsing a string")
          key := k
          ty := ((schema kind).lookup k).getD ""
          if !ty.isEmpty && (members.lookup k).isSome then throw (loc src tail (fieldMsg "duplicate" k))
          let ':'::ys := skipWS tail | throw (loc src ((skipWS tail).drop 1) "expected \x60:\x60")
          rest := skipWS ys
          if rest.head? == some 'n' && !(required kind).contains k && ty != "bool" && ty != "Bindings" then
            ty := ""
        let (v,ys) ← decode src fuel ty rest
        members := (key,v) :: members
        rest := skipWS ys
      let endRest := rest.drop 1
      if obj then
        for k in required kind do
          if (members.lookup k).isNone then throw (loc src endRest (fieldMsg "missing" k))
        let fields := members.filter fun (_,v) => match v with | .null => false | _ => true
        return (normalize kind (.obj fields), endRest)
      return (.arr (members.reverse.map Prod.snd), endRest)
    let some (v,ys) := parseValue 128 xs | do
      if xs.isEmpty then throw (loc src [] "EOF while parsing a value")
      if xs.head? == some '"' then throw (loc src [] "EOF while parsing a string")
      if ['n','f','t'].contains (xs.headD ' ') then throw (loc src (xs.drop 2) "expected ident")
      throw (loc src (xs.drop 1) "expected value")
    if kind.isEmpty then return (v,ys)
    match v with
    | .str s =>
      if kind == "ver" then
        if let some msg := versionError s then throw (loc src ys msg)
      if ["paths","str","ver"].contains kind then return (v,ys)
    | .bool _ => if kind == "bool" then return (v,ys)
    | .arr [] =>
      if kind == "Bindings" then return (bindings .null,ys)
      if obj then throw (loc src ys ("invalid length 0, expected struct " ++ kind ++ " with " ++ toString (schema kind).length ++ " elements"))
    | _ => pure ()
    if kind == "paths" then throw (loc src ys "data did not match any variant of untagged enum PathsJSON")
    let want := if obj then "struct " ++ kind else if arr then "a sequence"
      else if kind == "bool" then "a boolean" else if kind == "ver" then "semver version" else "a string"
    let endPos := match v with | .obj _ | .arr _ => xs.drop 1 | _ => ys
    throw (loc src endPos ("invalid type: " ++ typeName v ++ ", expected " ++ want))

def generate (c : Ctx) (dir raw : String) (config : J) : Out := Id.run do
  let update := c.has "update"
  let mut msg := ""
  let mut writes : Assoc := []
  if update && raw != config.pretty then
    msg := "Updating tree-sitter.json\n"
    writes := [(join dir "tree-sitter.json", config.pretty)]
  let some grammar := (config.get "grammars").items.head? |
    return { code := 101, writes, stderr := msg ++
      "\nthread 'main' (7) panicked at library/alloc/src/vec/mod.rs:2019:13:\nswap_remove index (is 0) should be < len (is 0)\nnote: run with \x60RUST_BACKTRACE=1\x60 environment variable to display a backtrace\n" }
  let v := params grammar (config.get "metadata")
  let b := config.get "bindings"
  for (k, files) in targets do
    if let .bool false := b.get k then continue
    for (filename, contents) in files v do
      if (filename.splitOn "/").contains ".." then continue
      let path := join dir filename
      match c.read path with
      | none => if !c.isDir path then writes := (path,contents) :: writes
      | some old =>
        if update then
          if filename == "package.json" && ((parseJson old).getD .null).string "type" != "module" then
            msg := msg ++ "Migrating package.json to ESM\n"
          if filename == "grammar.js" && old.contains "module.exports" then
            msg := msg ++ "Migrating grammars.js to ESM\n"
            writes := (path,old.replace "module.exports =" "export default") :: writes
          if [".gitignore",".gitattributes"].contains filename && !old.contains "zig" then
            msg := msg ++ "Adding zig entries to " ++ filename ++ "\n"
          if (filename == "Makefile" && old != contents) || filename.endsWith "/__init__.py" then
            msg := msg ++ "Replacing " ++ ((filename.splitOn "/").getLast?.getD filename) ++ "\n"
            writes := (path,contents) :: writes
  return { stderr := msg, writes := writes.reverse }

def run (c : Ctx) : Out :=
  let dir := norm (c.get "grammar-path")
  let file := join dir "tree-sitter.json"
  match c.read file with
  | none => if c.isDir file then error "Failed to read tree-sitter.json\n\nCaused by:\n    Is a directory (os error 21)"
            else error "IO error: not a terminal"
  | some raw =>
    let src := raw.toList
    match decode src 16 "TreeSitterJSON" (skipWS src) with
    | .error msg => error msg
    | .ok (config,rest) =>
      let remaining := skipWS rest
      if !remaining.isEmpty then error (loc src (remaining.drop 1) "trailing characters")
      else generate c dir raw config

end Ts.InitRepo
