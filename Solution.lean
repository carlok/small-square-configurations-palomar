/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmallSquareConfigurations

public section

/-!
# Proved solution

The proved counterpart of the declaration stated in `Challenge.lean`. Comparator
checks that it has exactly the same name and type as its counterpart there, and
that it depends on no axiom beyond `propext`, `Quot.sound` and `Classical.choice`.

The proof is the library theorem
`SmallSquareConfigurations.two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le`,
whose statement is the same. Put `m = 2n − 4` and suppose that `F` carries no configuration.

* `SmallSquareConfigurations.two_by_three_configuration_of_common_root_or_degree_lt`: if the
  elements of `F` have a common zero, or none has degree exactly `m`, then `F` is, after division,
  a space of degree at most `2n − 5`, where the pencil `(1, X)` gives a configuration.
* `SmallSquareConfigurations.exists_fixed_scheme_of_not_two_by_three_configuration` (Steps 1–3):
  a linear form of maximal Hankel rank `ρ` vanishing on `F²` has Hankel kernel `w · P_{m−ρ}` by
  Sylvester's theorem (`SmallSquareConfigurations.sylvester_hankel_kernel`), and
  `w · P_{2m−ρ} ⊆ F²`.
* The change of variable `f ↦ X^m f(t + 1/X)` at a `t` with `w(t) ≠ 0` keeps every hypothesis
  and gives `w` the exact degree `ρ`.
* `SmallSquareConfigurations.two_by_three_configuration_of_fixed_scheme_of_natDegree_eq`
  (Steps 3–7) works in `A = k[X]/(w)`: a subalgebra of codimension at least two containing the
  image of `F` gives a pencil with a three-dimensional kernel
  (`SmallSquareConfigurations.exists_pencil_finrank_ker_ge_of_le_subalgebra_mul`), and for
  `n = 6` the configuration comes from the conductor and a binary quadratic form
  (`SmallSquareConfigurations.exists_quadratic_divisor_pencil_of_finrank_eq_six`).
-/

namespace SmallSquareConfigurations

open Polynomial

theorem two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le_theorem {k : Type*}
    [Field k] [IsAlgClosed k] (n : ℕ) (hn : 6 ≤ n)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧
      ∀ i j, x i * y j ∈ F :=
  two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le n hn F hF hdim hsq

end SmallSquareConfigurations
