import Lake
open Lake DSL

/-!
# lakefile.lean — IDE project model only.

Bazel owns the real build and tests in this repository; Lake exists so that
`lake serve` / editors resolve imports like `Pg.Protocol.Message` from the
repo root.

Use Bazel for validation:

  bazel test //...
-/

package «pg-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
    "4fd842088c687cde8316a11be9416e08dc5b6186"

lean_lib «Pg» where
  srcDir := "."
  roots := #[`Pg]
