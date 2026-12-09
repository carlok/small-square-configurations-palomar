/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- The whole of Mathlib is imported on purpose. `Solution` sees all of Mathlib
-- through the proof development, and Comparator compares the two statements as
-- elaborated terms, instance arguments included. Importing the same closure here
-- makes the instances found for the product of submodules and for `Module.finrank`
-- the same in both.
module

public import Mathlib

public section

/-!
# Spaces of polynomials with a small square carry a 2 × 3 configuration

Let `k` be an algebraically closed field, `n ≥ 6`, and `F` an `n`-dimensional space of
polynomials in `k[X]` of degree at most `2n − 4`. Write `F²` for the span of the products `fg`,
`f, g ∈ F`. If `dim F² ≤ 3n − 3`, then `F` carries a *configuration*: linearly independent
`x₁, x₂` and linearly independent `y₁, y₂, y₃` in `k[X]` with all six products `xᵢ yⱼ` in `F`.

Equivalently, a configuration-free `n`-dimensional `F ⊆ P_{2n−4}`, `n ≥ 6`, has
`dim F² ≥ 3n − 2`. The function-field versions of Freiman's `3k − 4` theorem
(Bachoc–Couvreur–Zémor, arXiv:1709.00087; Couvreur–Zémor, arXiv:2408.00183; Tanısalı–Wessel,
arXiv:2609.06822) describe the spaces with `dim F² ≤ 3n − 4`; this statement is about the next
value, `3n − 3`, in one degree.

## Reading the Lean statement

* `k[X]` is `Polynomial k`, and `F : Submodule k k[X]` is a `k`-subspace of it.
* `F ≤ degreeLT k (2 * n - 3)` says that every element of `F` has degree `< 2n − 3`, that is
  `≤ 2n − 4`. With `n ≥ 6` the truncated subtraction of `ℕ` does not truncate.
* `Module.finrank k F = n` says that `dim F = n`.
* `F * F` is the product of submodules of the `k`-algebra `k[X]`, the span of the products
  `f * g` with `f, g ∈ F`, so `Module.finrank k ↥(F * F) ≤ 3 * n - 3` is `dim F² ≤ 3n − 3`.
* The conclusion gives `x : Fin 2 → k[X]` and `y : Fin 3 → k[X]`, each linearly independent over
  `k`, with `x i * y j ∈ F` for all `i, j`. The configuration lies in `k[X]`, not only in `k(X)`.

The hypothesis `IsAlgClosed k` is used twice in the proof: for an element of `F` prime to a given
polynomial, and for `n = 6`, where the configuration comes from a zero of a binary quadratic form.
-/

namespace SmallSquareConfigurations

open Polynomial

/-- **Theorem D** (2026). Over an algebraically closed field `k`, for `n ≥ 6`, an `n`-dimensional
space `F` of polynomials of degree at most `2n − 4` with `dim F² ≤ 3n − 3` carries a 2 × 3
configuration: linearly independent `x₁, x₂` and `y₁, y₂, y₃` with every `xᵢ yⱼ ∈ F`. -/
theorem two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le_theorem {k : Type*}
    [Field k] [IsAlgClosed k] (n : ℕ) (hn : 6 ≤ n)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧
      ∀ i j, x i * y j ∈ F := by
  sorry

end SmallSquareConfigurations
