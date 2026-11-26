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
  "https://github.com/pb64-lean/tls13-lean-priv.git" @
    "f475373f5c46b9917d72089f37d1ee1062e58756"

lean_lib «Pg» where
  srcDir := "."
  roots := #[`Pg]
