/-
Origin: `Diaz/Mirror/finrank_adjoinRoot_eq_natDegree.lean` in https://github.com/carlok/diaz-modulus-lean
(commit ad432ce251134db0ca7c97214dd90f7c8bf559aa), Apache-2.0.

Copied verbatim except for the renames of the import paths and of the namespace `Diaz` to
`SmallSquareConfigurations`. The header of the origin file follows; the paths and names it gives are
those of diaz-modulus-lean.

Mirrored from Prove2Me: `DiazModulus.finrank_adjoinRoot_eq_natDegree`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/DiazModulus.finrank_adjoinRoot_eq_natDegree__0dd00341.lean.txt`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/
module

public import Mathlib

public section

namespace SmallSquareConfigurations

open Polynomial

/-- `dim k[X]/(w) = deg w` (via `AdjoinRoot.powerBasis`). -/
theorem finrank_adjoinRoot_eq_natDegree {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) :
    Module.finrank k (AdjoinRoot w) = w.natDegree := by
  rw [(AdjoinRoot.powerBasis hw).finrank, AdjoinRoot.powerBasis_dim]

end SmallSquareConfigurations
