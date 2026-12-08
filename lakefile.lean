import Lake
open Lake DSL

/-!
`lake build` builds the Pg library and its native CString helper.
Bazel also links the TLS dependency's HACL* bindings and runs the test suite.
-/

package «pg-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
    "0afdbe38f53e5ad3c8906aaf59eb9ff47e1337c0"

target cstringAscii pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "Pg" / "Protocol" / "cstring_ascii.c")
  buildLeanO (pkg.irDir / "cstring_ascii.o") src (traceArgs := #["-fPIC", "-O2"])

@[default_target]
lean_lib «Pg» where
  srcDir := "."
  roots := #[`Pg]
  moreLinkObjs := #[cstringAscii]
  defaultFacets := #[LeanLib.staticFacet]
