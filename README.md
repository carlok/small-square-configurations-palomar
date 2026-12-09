# Spaces of polynomials with a small square carry a 2 × 3 configuration, in Lean 4

This repository holds one theorem and its proof, extracted from a larger
library so that it can be checked on its own.

**Theorem.** Let k be an algebraically closed field, n ≥ 6, and F ⊆ k[X] an
n-dimensional space of polynomials of degree at most 2n − 4. Let F² be the span
of the products fg with f, g ∈ F. If dim F² ≤ 3n − 3, then F carries a
*configuration*: linearly independent x₁, x₂ and linearly independent y₁, y₂, y₃
in k[X] with all six products xᵢyⱼ in F.

```lean
theorem SmallSquareConfigurations.two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le_theorem
    {k : Type*} [Field k] [IsAlgClosed k] (n : ℕ) (hn : 6 ≤ n)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧
      ∀ i j, x i * y j ∈ F
```

**The same theorem, geometrically.** Put r = n − 1. A basis of F maps the
projective line to a rational curve C of degree at most 2r − 2 spanning ℙʳ.
Linear forms on C are the elements of F and quadrics on C are the elements of
F², so dim F² is the number of conditions C imposes on quadrics. A
configuration is a 2 × 3 matrix of linear forms whose 2 × 2 minors vanish on C.
So: *over an algebraically closed field, a rational curve of degree at most
2r − 2 spanning ℙʳ, r ≥ 5, that imposes at most 3r conditions on quadrics (lies
on at least (r − 1)(r − 2)/2 independent quadrics) lies on the rank-one locus of
a 1-generic 2 × 3 matrix of linear forms.* The Lean states the algebraic form
above.

Read the other way round: an n-dimensional space of polynomials of degree at
most 2n − 4 with no configuration has dim F² ≥ 3n − 2. The theorem is called
Theorem D in the notes where its proof was first written (below); the name is
theirs.

**Context.** For a space F of rational functions over an algebraically closed
field, the function-field analogues of Freiman's 3k − 4 theorem describe the
spaces whose square is small: Bachoc, Couvreur and Zémor
([arXiv:1709.00087](https://arxiv.org/abs/1709.00087); *Algebraic
Combinatorics* 1 (2018)), who took the first steps, Couvreur and Zémor
([arXiv:2408.00183](https://arxiv.org/abs/2408.00183), 2024), who prove the
analogue of the 3k − 4 theorem, and Tanısalı and Wessel
([arXiv:2609.06822](https://arxiv.org/abs/2609.06822), 2026), who find
high-dimensional Riemann–Roch spaces inside spaces with small squares. All three
stop at dim F² ≤ 3 dim F − 4. The theorem here is about the next value,
3n − 3, in one degree (2n − 4), and its conclusion is a configuration, that is,
a 2 × 3 matrix of functions whose entries span part of F, rather than a
Riemann–Roch space. It was not found in the sources read: these three papers
(the second and third read in full), Wessel
([arXiv:2405.10724](https://arxiv.org/abs/2405.10724), 2024), and the
Castelnuovo-theory sources of the section below. That is a statement about what was
read, not a claim of priority.

`Challenge.lean` explains how to read the Lean statement.

## Relation to Castelnuovo theory

The geometric form puts the theorem next to Castelnuovo theory, which turns
counts of quadrics through a curve into a scroll. That literature was read on
9 December 2026 by two Claude agents (not humans), the second trying to refute
the first; what follows is what both readings support. Page numbers are those
of the arXiv versions read.

- **Where the theorem sits.** If F has a common zero or no element of degree
  exactly 2n − 4, a configuration follows by linear algebra alone. Otherwise C
  has degree 2c, c = r − 1, and Park's bound on the number a₂ of quadrics
  through a variety, a₂ ≤ C(c + 1, 2) − min{d − c − 1, c}
  ([arXiv:1909.04859](https://arxiv.org/abs/1909.04859), (1.1), p. 2), gives
  dim F² ≥ 3n − 4. So the theorem concerns dim F² ∈ {3n − 4, 3n − 3}.
- **Range.** The generalized Castelnuovo lemma (Fano, Eisenbud–Harris,
  *Curves in projective space*, 1982, pp. 103–106, as cited by Pereira–Pirio,
  [arXiv:1107.0595](https://arxiv.org/abs/1107.0595), Prop. 2.3.14, p. 73;
  Petrakiev, [arXiv:math/0604517](https://arxiv.org/abs/math/0604517),
  Lemma 3.3, p. 10) applied to points of the curve gives a configuration for
  dim F² ≤ 3n − 5. At dim F² = 3n − 4, Park's Proposition 3.1(2), p. 5, the case
  k = c of its hypothesis 1 ≤ k ≤ c in characteristic 0, gives only that the
  curve is arithmetically Cohen–Macaulay; the configuration then takes a short
  further step (Lemma G and Corollary T4 of the notes) that was not found in
  print. dim F² = 3n − 3 is the case k = c + 1, beyond Proposition 3.1, and no
  printed result read reaches it.
- **The classical statements need long curves.** Classical Castelnuovo
  (d ≥ 2c + 3), Fano (d ≥ 2c + 5) and Park's Theorem 1.4, p. 3, need a degree
  above 2c; Park's classifications, Theorems 1.2–1.3, p. 2, need at most 3
  quadrics fewer than the maximum, while here it is c ≥ 4 fewer. Han, Kwak and
  Lee ([arXiv:2512.14454](https://arxiv.org/abs/2512.14454), Tables 1–2,
  pp. 2–3) classify, for d ≥ 2e, only the extremal value C(e, 2) + 1; the
  value C(e, 2) of this case appears only in rows that assume d ≥ 2e + 1. A hyperplane section of C,
  2r − 2 points in ℙʳ⁻¹, imposes independent conditions on quadrics, so
  Castelnuovo's lemma (Pereira–Pirio, Prop. 2.3.2, p. 66) says nothing about it.
- **Characteristic.** Park, Petrakiev and Han–Kwak–Lee work in characteristic
  0. The theorem holds over every algebraically closed field.
- **A configuration is not a scroll.** Rational curves with r − 2 general
  nodes, embedded linearly normally, have dim F² = 3n − 4. On a scroll they
  would have class 2H (printed independently in Han–Kwak–Lee, Theorem F), which
  r − 2 ≥ 3 general nodes rule out; so for r ≥ 6 they lie on no surface of
  minimal degree, and for r = 5 only on the Veronese surface, when
  O_C(1) ≅ ω_C^⊗2. The theorem gives them a configuration. So it cannot be
  derived through "C lies on a surface scroll".
- **Sharpness.** For n = 6 the bound is sharp: a space F of dimension 6 inside
  the polynomials of degree at most 8 with f(3) = 7f(−5) (one node, F of
  codimension 2 there), with random integer coefficients, has dim F² = 16 = 3n − 2
  and no configuration, checked exactly over ℚ (the map F ⊗ I₂ → Sym³F is
  injective, rank 30 of 30). For n ≥ 7 sharpness is open. The script is in the
  library, `reports/fable-solo-rounds-2026-12/castelnuovo/`.
- **Function-field Freiman.** Couvreur–Zémor (Thm. 1), Tanısalı–Wessel
  (Conjecture A) and Wessel ([arXiv:2405.10724](https://arxiv.org/abs/2405.10724),
  the case dim S² = 2 dim S + 1 for rational function fields) stop at 3k − 4 or
  below.

The theorem was not found in these sources either. That is a statement about
what was read, not a claim of priority.

## The mathematics in short

Put m = 2n − 4 and suppose F carries no configuration.

1. **Reduction.** If the elements of F have a common zero, or none has degree
   exactly m, then after division F lies in degree 2n − 5, where the pencil
   (1, X) already gives a configuration.
2. **Steps 1–3: Hankel forms.** A linear form ψ on k[X] vanishing on F² gives a
   Hankel form (f, g) ↦ ψ(fg) on the polynomials of degree at most m, which is
   degenerate. By Sylvester's theorem (1851; Iarrobino–Kanev, *Power Sums,
   Gorenstein Algebras, and Determinantal Loci*, Ch. 1) its kernel is
   w · P_{m−ρ}, ρ its rank. Two forms of maximal rank with non-proportional w
   would give a configuration; a semicontinuity argument then gives
   w · P_{2m−ρ} ⊆ F².
3. **Change of variable.** f ↦ X^m f(t + 1/X), at a t with w(t) ≠ 0, keeps
   every hypothesis and gives w the exact degree ρ.
4. **Steps 3–7: the algebra A = k[X]/(w).** Let S be the image of F/f₀ in A for
   an f₀ ∈ F prime to w. If S or S² is a subalgebra B of codimension p ≥ 2, the
   ratio q₂/q₁ of two polynomials of degree at most ρ − p whose classes are
   orthogonal to B for the residue pairing gives a pencil with a
   three-dimensional kernel in F, by one duality count in A (Corollary T4).
   Otherwise an ideal of codimension two (Lemma K) makes k[S] a subalgebra of
   codimension n − 5, and Corollary T4 applies for n ≥ 7; for n = 6 the
   configuration comes from the conductor of k[S] and a binary quadratic form,
   which has a zero because k is algebraically closed.

The notes prove Corollary T4 with a singular curve and its dualizing sheaf
(Serre, *Groupes algébriques et corps de classes*, Ch. IV). The Lean proof
replaces that by the linear algebra in A sketched above, over any field.
Algebraic closure is used only for f₀ and for n = 6.

## Where the proof lives

The canonical home of this proof is **https://github.com/carlok/diaz-modulus-lean**,
a library on Diaz's conjecture in which the question arose. There the theorem is
`Diaz.two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le`, in
[`Diaz/Mirror/two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le.lean`](https://github.com/carlok/diaz-modulus-lean/blob/master/Diaz/Mirror/two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le.lean),
since 9 December 2026. The fifty modules in `SmallSquareConfigurations/Basic/`
are its import closure at commit `ad432ce`, copied verbatim apart from the
renamed import paths and namespace (`Diaz` to `SmallSquareConfigurations`). Each
file's header names the file it came from. Corrections are made in the library
first. Chapter 14 of the library's blueprint gives every step in prose, and the
notes and referee reports are in its `reports/fable-solo-rounds-2026-12/`.

All fifty modules come from `Diaz/Mirror/`: each is a proof submitted to the
Prove2Me platform and accepted there. No other module of the library is needed.
One of them, `sylvester_hankel_kernel`, is Sylvester's theorem on the kernel of
a degenerate Hankel form, over any field; it is included as a module of this
proof, and no other formal proof of it was found. The library has one more
statement of the same proof, `hankel_form_eq_zero_on_degreeLT_iff`, which no
step uses; it is not included.

## What is here

| File | Contents |
| --- | --- |
| `Challenge.lean` | The statement, with `sorry`, and how to read it. Imports Mathlib only. |
| `Solution.lean` | The same declaration, proved by `SmallSquareConfigurations.two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le`. |
| `SmallSquareConfigurations/` | The proof development: fifty modules, 4,655 lines in the original. |
| `comparator.json` | Which declaration Comparator compares, and the permitted axioms. |
| `formalization.yaml` | Sources, provenance, scope, automation and review. |

## Other formal work

None known for this theorem. No formal proof of Sylvester's theorem on Hankel
forms was found either.

## Build and check

Lean `v4.36.0` and Mathlib `v4.36.0`, as pinned in `lean-toolchain` and
`lake-manifest.json`.

```sh
lake exe cache get                                # Mathlib build cache
lake build                                        # library, Challenge, Solution
python3 scripts/check_axioms.py                   # propext, Classical.choice, Quot.sound only
python3 scripts/check-lean-sources.py             # module headers, 10,000-line cap
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh                    # Linux only
```

`verify-comparator.sh` runs the `lake comparator` that ships with the pinned
toolchain. It checks that `Solution` proves exactly the statement of
`Challenge` with only the permitted axioms, replaying the proof through Lean's
kernel and the toolchain's independent kernels NanoDa and con-ron. Its sandbox
uses bubblewrap, which needs Linux, so this step does not run on macOS; CI runs it
on Ubuntu.

## How it was made

Claude models and agents (Anthropic) wrote all of it, under the direction of
Carlo Perassi, who is responsible for it. A Claude model, working alone, wrote
the informal proof in timed rounds of notes. Two blind referees, independent
Claude agents, read it and found it correct with fixable gaps. Claude agents
then planned the formal proof, wrote the Lean statements and proofs, and
submitted the fifty proofs to the Prove2Me platform, which checked and accepted
them; they were then mirrored into diaz-modulus-lean. A Claude agent made this
extract and wrote the texts here. No mathematician has reviewed the notes, the
Lean code or the Challenge statement; the correctness of the proof rests on
Lean's kernel, and in Comparator on the independent kernels as well.

## Licence

Apache-2.0; see [`LICENSE`](LICENSE).
