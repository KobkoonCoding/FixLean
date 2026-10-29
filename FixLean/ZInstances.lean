import FixLean.IVMSPAFamily
import FixLean.ForwardBackward

/-!
# Instances of condition (Z)

Condition (Z) (`ZCondition`) is the hypothesis on the family `{Tₙ}` in the family versions of
IVMSPA and MTIVA. This file gives sufficient conditions and non-constant instances, all in a
real inner product space (finite dimension is not needed here).

* `zCondition_of_NST`: the `Tₙ ≡ T`-type part of Remark 1 of Janngam et al. (2023): if `T` is
  nonexpansive, `Fix T ⊆ ⋂ₙ Fix Tₙ`, and `{Tₙ}` satisfies the NST-condition (I) with respect to
  `T` (bounded `u` and `uₙ − Tₙ uₙ → 0` imply `uₙ − T uₙ → 0`), then (Z) holds.
* `zCondition_relaxed`: `Tₙ = (1 − λₙ) I + λₙ T` with `λₙ ≥ λ > 0` (a genuinely non-constant
  family) satisfies (Z). `λₙ ≤ 1` is only needed for nonexpansiveness (`relaxed_nonexpansive`)
  when plugging the family into the family theorems.
* `zCondition_proxGrad`: `Tₙ = P ∘ (I − cₙ G)` with a **fixed** nonexpansive `P`, `G`
  co-coercive with constant `1/L`, and `cₙ → c ∈ [0, 2/L]`, satisfies (Z) provided
  `Fix T ⊆ ⋂ₙ Fix Tₙ` for `T = P ∘ (I − c G)`. A fixed `P` stands in for `prox_{cₙ g}`, and the
  fixed-point inclusion is a hypothesis (it holds automatically for `c, cₙ > 0` when `P = P_C`,
  i.e. projected gradient). The family theorems need `cₙ ∈ [0, 2/L]` separately, for
  nonexpansiveness of each `Tₙ`. The paper's prox-gradient family with varying `prox_{cₙ g}`
  (its Lemma 1) is not formalized.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- **NST-condition (I) implies (Z).** If `T` is nonexpansive, every fixed point of `T` is a
common fixed point of the `Tₙ`, and bounded `u` with `uₙ − Tₙ uₙ → 0` has `uₙ − T uₙ → 0`, then
`{Tₙ}` satisfies condition (Z). -/
theorem zCondition_of_NST {Tf : ℕ → E → E} {T : E → E}
    (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) (hsub : ∀ p, T p = p → ∀ n, Tf n p = p)
    (hNST : ∀ u : ℕ → E, (∃ C, ∀ n, ‖u n‖ ≤ C) →
      Tendsto (fun n => u n - Tf n (u n)) atTop (𝓝 0) →
        Tendsto (fun n => u n - T (u n)) atTop (𝓝 0)) :
    ZCondition Tf := by
  intro u hb hu p hp m
  exact hsub p (zCondition_const hT u hb (hNST u hb hu) p hp 0) m

/-- Fixed points of the relaxation `(1 − λ) I + λ T` with `λ ≠ 0` are the fixed points of `T`. -/
lemma relaxed_fixed_iff {T : E → E} {lam : ℝ} (hlam : lam ≠ 0) (p : E) :
    (1 - lam) • p + lam • T p = p ↔ T p = p := by
  constructor
  · intro h
    have e : lam • (T p - p) = 0 := by
      rw [smul_sub]
      calc lam • T p - lam • p = ((1 - lam) • p + lam • T p) - p := by module
        _ = 0 := by rw [h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hlam)
  · intro h
    rw [h]
    module

/-- The relaxation `(1 − λ) I + λ T` of a nonexpansive `T` with `λ ∈ [0, 1]` is nonexpansive. -/
lemma relaxed_nonexpansive {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : E) :
    ‖((1 - lam) • x + lam • T x) - ((1 - lam) • y + lam • T y)‖ ≤ ‖x - y‖ := by
  have e : ((1 - lam) • x + lam • T x) - ((1 - lam) • y + lam • T y) =
      (1 - lam) • (x - y) + lam • (T x - T y) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
  have := mul_le_mul_of_nonneg_left (hT x y) h0
  linarith

/-- **A non-constant instance of (Z): relaxations.** If `T` is nonexpansive and
`λₙ ≥ λ > 0`, the family `Tₙ = (1 − λₙ) I + λₙ T` satisfies condition (Z) (and
`⋂ₙ Fix Tₙ = Fix T` by `relaxed_fixed_iff`). `λₙ ≤ 1` is only needed for nonexpansiveness
(`relaxed_nonexpansive`) when plugging the family into the family theorems. -/
theorem zCondition_relaxed {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {lam : ℕ → ℝ} {l : ℝ} (hl : 0 < l) (hlo : ∀ n, l ≤ lam n) :
    ZCondition (fun n x => (1 - lam n) • x + lam n • T x) := by
  refine zCondition_of_NST hT (fun p hp n => (relaxed_fixed_iff
    (hl.trans_le (hlo n)).ne' p).2 hp) fun u _ hu => ?_
  refine squeeze_zero_norm (a := fun n => ‖u n - ((1 - lam n) • u n + lam n • T (u n))‖ / l)
    (fun n => ?_) (by simpa using (hu.norm).div_const l)
  have e : u n - ((1 - lam n) • u n + lam n • T (u n)) = lam n • (u n - T (u n)) := by module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (hl.trans_le (hlo n)), le_div_iff₀ hl,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hlo n) (norm_nonneg _)

/-- A `1/L`-co-coercive map (`‖G x − G y‖² ≤ L ⟪G x − G y, x − y⟫`) is `L`-Lipschitz. -/
lemma lipschitz_of_cocoercive {G : E → E} {L : ℝ} (hL : 0 < L)
    (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ L * ⟪G x - G y, x - y⟫) (x y : E) :
    ‖G x - G y‖ ≤ L * ‖x - y‖ := by
  have h1 : ‖G x - G y‖ ^ 2 ≤ L * (‖G x - G y‖ * ‖x - y‖) :=
    (hG x y).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hL.le)
  by_contra hlt
  have hlt' := not_le.1 hlt
  have hpos : 0 < ‖G x - G y‖ := lt_of_le_of_lt (by positivity) hlt'
  nlinarith

/-- **A non-constant prox-gradient-type instance of (Z).** Let `P` be a fixed nonexpansive map
(standing in for `prox_{cₙ g}`), `G` with `‖G x − G y‖² ≤ L ⟪G x − G y, x − y⟫` (`L > 0`),
`cₙ → c` with `0 ≤ c ≤ 2/L`, and `T = P ∘ (I − c G)`. If every fixed point of `T` is a fixed point
of every `Tₙ = P ∘ (I − cₙ G)` (a hypothesis here), then `{Tₙ}` satisfies condition (Z).
The NST-condition (I) comes from `‖Tₙ u − T u‖ ≤ |cₙ − c| ‖G u‖`. -/
theorem zCondition_proxGrad {P G : E → E} {L c : ℝ} {cs : ℕ → ℝ} (hL : 0 < L) (hc0 : 0 ≤ c)
    (hcL : c ≤ 2 / L) (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ L * ⟪G x - G y, x - y⟫)
    (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) (hcs : Tendsto cs atTop (𝓝 c))
    (hsub : ∀ p, P (p - c • G p) = p → ∀ n, P (p - cs n • G p) = p) :
    ZCondition (fun n x => P (x - cs n • G x)) := by
  refine zCondition_of_NST (T := fun x => P (x - c • G x))
    (forwardBackward_nonexpansive hL hc0 hcL hG hP) hsub fun u hb hu => ?_
  obtain ⟨C, hC⟩ := hb
  set K := ‖G 0‖ + L * C with hK
  have hGu : ∀ n, ‖G (u n)‖ ≤ K := fun n => by
    have h1 := lipschitz_of_cocoercive hL hG (u n) 0
    rw [sub_zero] at h1
    have h2 := norm_sub_norm_le (G (u n)) (G 0)
    have h3 := mul_le_mul_of_nonneg_left (hC n) hL.le
    linarith
  have hcK : Tendsto (fun n => |cs n - c| * K) atTop (𝓝 0) := by
    have := ((hcs.sub_const c).abs).mul_const K
    simpa using this
  refine squeeze_zero_norm (a := fun n => ‖u n - P (u n - cs n • G (u n))‖ + |cs n - c| * K)
    (fun n => ?_) (by simpa using hu.norm.add hcK)
  have e : u n - P (u n - c • G (u n)) = (u n - P (u n - cs n • G (u n))) +
      (P (u n - cs n • G (u n)) - P (u n - c • G (u n))) := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (hP _ _).trans ?_
  have e2 : (u n - cs n • G (u n)) - (u n - c • G (u n)) = (c - cs n) • G (u n) := by module
  rw [e2, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hGu n) (abs_nonneg _)

end FixLean
