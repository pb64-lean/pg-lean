import Lake
open Lake DSL

/-!
`lake build` builds the Pg library and its native CString helper.
Alongside Bazel's native build, `tls13-lean` provides the optional
`tls13_native` library that Lake builds and links into downstream executables.
-/

package «pg-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
    "49b7b5e00aa97eaedcdf7d8436bc97497c405642"

target cstringAscii pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "Pg" / "Protocol" / "cstring_ascii.c")
  buildLeanO (pkg.irDir / "cstring_ascii.o") src (traceArgs := #["-fPIC", "-O2"])

@[default_target]
lean_lib «Pg» where
  srcDir := "."
  roots := #[`Pg]
  moreLinkObjs := #[cstringAscii]
  defaultFacets := #[LeanLib.staticFacet]
