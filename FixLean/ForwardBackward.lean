import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The forward–backward operator

For minimizing `f + g` with `f` convex and `L`-smooth, the forward–backward operator is
`T = P ∘ (I - γ ∇f)` with `P = prox_{γ g}`. This file proves that the forward step
`x ↦ x - γ • G x` is `(γ L / 2)`-averaged and that `T` is nonexpansive for `0 ≤ γ ≤ 2 / L`.

Modelling choices (mathlib has neither a proximal operator nor the Baillon–Haddad theorem):
* the gradient `∇f` is an arbitrary map `G : E → E` assumed to be `1/L`-co-coercive,
  `⟪G x - G y, x - y⟫ ≥ (1/L) ‖G x - G y‖²` (written `‖G x - G y‖² ≤ L ⟪G x - G y, x - y⟫`).
  By the Baillon–Haddad theorem this holds when `G = ∇f` for a convex `f` with
  `L`-Lipschitz gradient, but that implication is not formalized here;
* the backward step `prox_{γ g}` is an arbitrary nonexpansive map `P`
  (proximal maps of proper convex lsc functions are firmly nonexpansive, hence nonexpansive).

Reference: H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in
Hilbert Spaces*, 2nd ed., Springer 2017, Proposition 4.39 and Section 26.5
(citation to be verified).
-/

open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Key estimate for the forward step: if `‖G x - G y‖² ≤ L ⟪G x - G y, x - y⟫` with `L > 0`
and `γ ≥ 0`, then
`‖(x - γ G x) - (y - γ G y)‖² ≤ ‖x - y‖² - γ (2 / L - γ) ‖G x - G y‖²`. -/
lemma forward_step_sq_le {G : E → E} {L γ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ)
    (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ L * ⟪G x - G y, x - y⟫) (x y : E) :
    ‖(x - γ • G x) - (y - γ • G y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - γ * (2 / L - γ) * ‖G x - G y‖ ^ 2 := by
  have hexp : (x - γ • G x) - (y - γ • G y) = (x - y) - γ • (G x - G y) := by
    rw [smul_sub]; abel
  rw [hexp, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm]
  have h1 : ‖G x - G y‖ ^ 2 / L ≤ ⟪G x - G y, x - y⟫ := by
    rw [div_le_iff₀ hL, mul_comm]; exact hG x y
  have h2 : γ * (‖G x - G y‖ ^ 2 / L) ≤ γ * ⟪G x - G y, x - y⟫ :=
    mul_le_mul_of_nonneg_left h1 hγ
  have h3 : γ * (2 / L - γ) * ‖G x - G y‖ ^ 2 = 2 * (γ * (‖G x - G y‖ ^ 2 / L)) -
      γ ^ 2 * ‖G x - G y‖ ^ 2 := by
    field_simp
  rw [h3]
  linarith

/-- **The forward step is averaged.** If `G` is `1/L`-co-coercive (`L > 0`) and
`0 < γ < 2 / L`, then `x ↦ x - γ G x` equals `(1 - a) • id + a • N` with `a = γ L / 2 ∈ (0, 1)`
and `N x = x - (2 / L) G x` nonexpansive. -/
theorem forward_step_averaged {G : E → E} {L γ : ℝ} (hL : 0 < L) (hγ0 : 0 < γ)
    (hγL : γ < 2 / L) (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ L * ⟪G x - G y, x - y⟫) :
    let a := γ * L / 2
    let N : E → E := fun x => x - (2 / L) • G x
    (0 < a ∧ a < 1) ∧ (∀ x y, ‖N x - N y‖ ≤ ‖x - y‖) ∧
      ∀ x, x - γ • G x = (1 - a) • x + a • N x := by
  intro a N
  refine ⟨⟨by positivity, ?_⟩, fun x y => ?_, fun x => ?_⟩
  · have := (lt_div_iff₀ hL).1 hγL
    show γ * L / 2 < 1
    linarith
  · have h := forward_step_sq_le hL (by positivity : (0 : ℝ) ≤ 2 / L) hG x y
    rw [sub_self, mul_zero, zero_mul, sub_zero] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  · show x - γ • G x = (1 - γ * L / 2) • x + (γ * L / 2) • (x - (2 / L) • G x)
    rw [smul_sub, smul_smul, show γ * L / 2 * (2 / L) = γ by field_simp]
    module

/-- **The forward–backward operator is nonexpansive.** If `G` is `1/L`-co-coercive (`L > 0`),
`0 ≤ γ ≤ 2 / L`, and `P` is nonexpansive (for instance `P = prox_{γ g}`), then
`T x = P (x - γ G x)` is nonexpansive. -/
theorem forwardBackward_nonexpansive {G P : E → E} {L γ : ℝ} (hL : 0 < L) (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 2 / L) (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ L * ⟪G x - G y, x - y⟫)
    (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) (x y : E) :
    ‖P (x - γ • G x) - P (y - γ • G y)‖ ≤ ‖x - y‖ := by
  refine (hP _ _).trans ?_
  have h := forward_step_sq_le hL hγ0 hG x y
  have hnn : 0 ≤ γ * (2 / L - γ) * ‖G x - G y‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγ0 (by linarith)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

end FixLean
