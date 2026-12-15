import Lake
open Lake DSL

/-!
`lake build` builds the Pg library and its native CString and TCP helpers.
Alongside Bazel's native build, `tls13-lean` provides the optional
`tls13_native` library that Lake builds and links into downstream executables.
-/

package «pg-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
    "a7077f0071de8abedc724d968f60d0c770a4b227"

target cstringAscii pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "Pg" / "Protocol" / "cstring_ascii.c")
  buildLeanO (pkg.irDir / "cstring_ascii.o") src (traceArgs := #["-fPIC", "-O2"])

target socketAbort pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "Pg" / "Protocol" / "socket_abort.c")
  buildLeanO (pkg.irDir / "socket_abort.o") src (traceArgs := #["-fPIC", "-O2"])

@[default_target]
lean_lib «Pg» where
  srcDir := "."
  roots := #[`Pg]
  moreLinkObjs := #[cstringAscii, socketAbort]
  defaultFacets := #[LeanLib.staticFacet]
