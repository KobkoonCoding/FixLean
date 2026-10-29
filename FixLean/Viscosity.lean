import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Continuous
import FixLean.InertialKM
import FixLean.Xu

/-!
# Strong convergence of the viscosity approximation method (finite dimension)

Let `T : E → E` be nonexpansive with a fixed point and `h : E → E` a `k`-contraction (`k < 1`).
The viscosity iteration is `x (n+1) = α n • h (x n) + (1 - α n) • T (x n)`. If `α n ∈ [0, 1]`,
`α n → 0`, `∑ α n = ∞` and `∑ |α (n+1) - α n| < ∞`, then `x n` converges to the unique fixed
point `q` of `T` with `⟪h q - q, p - q⟫ ≤ 0` for every fixed point `p` of `T`
(that is, `q = P_{Fix T} (h q)`); uniqueness of such `q` is `viscosity_point_unique`.

Source: H.-K. Xu, *Viscosity approximation methods for nonexpansive mappings*,
J. Math. Anal. Appl. 298 (2004) 279–291, Theorem 2.2, with condition (iii) in the form
`∑ |α (n+1) - α n| < ∞`; the method goes back to A. Moudafi, J. Math. Anal. Appl. 241 (2000)
46–55 (citation to be verified). This file proves the finite-dimensional case.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fixed-point set of a nonexpansive map on a real inner product space is convex. -/
lemma convex_fixedPoints {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) :
    Convex ℝ {p : E | T p = p} := by
  intro p hp r hr a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hr ⊢
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • p + b • r
  have hzp : z - p = b • (r - p) := by simp only [z]; module
  have hzr : z - r = (1 - b) • (p - r) := by simp only [z]; module
  have h1 : ‖T z - p‖ ≤ b * ‖r - p‖ := by
    have := hT z p
    rwa [hp, hzp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at this
  have h2 : ‖T z - r‖ ≤ (1 - b) * ‖r - p‖ := by
    have := hT z r
    rwa [hr, hzr, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev p r] at this
  have e := norm_sq_convex_comb (T z - p) (T z - r) b
  rw [show (1 - b) • (T z - p) + b • (T z - r) = T z - z by simp only [z]; module,
    show (T z - p) - (T z - r) = r - p by abel] at e
  have h1' : ‖T z - p‖ ^ 2 ≤ (b * ‖r - p‖) ^ 2 := by gcongr
  have h2' : ‖T z - r‖ ^ 2 ≤ ((1 - b) * ‖r - p‖) ^ 2 := by gcongr
  have h3 : (1 - b) * ‖T z - p‖ ^ 2 ≤ (1 - b) * (b * ‖r - p‖) ^ 2 :=
    mul_le_mul_of_nonneg_left h1' ha
  have h4 : b * ‖T z - r‖ ^ 2 ≤ b * ((1 - b) * ‖r - p‖) ^ 2 := mul_le_mul_of_nonneg_left h2' hb
  have h5 : ‖T z - z‖ ^ 2 ≤ 0 := by nlinarith
  have h6 : ‖T z - z‖ = 0 := by nlinarith [norm_nonneg (T z - z)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

omit [InnerProductSpace ℝ E] in
/-- The fixed-point set of a continuous map is closed. -/
lemma isClosed_fixedPoints {T : E → E} (hT : Continuous T) : IsClosed {p : E | T p = p} :=
  isClosed_eq hT continuous_id

omit [InnerProductSpace ℝ E] in
/-- A nonexpansive map is continuous. -/
lemma continuous_of_nonexpansive {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) :
    Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    simpa [dist_eq_norm] using hT a b).continuous

/-- If `t² ≤ s t` with `s ≥ 0` then `t ≤ s`. -/
private lemma le_of_sq_le_mul {s t : ℝ} (hs : 0 ≤ s) (h : t ^ 2 ≤ s * t) : t ≤ s := by
  by_contra hlt
  have hlt' := not_le.1 hlt
  nlinarith

variable [FiniteDimensional ℝ E]

/-- **Existence of the viscosity limit.** If `K` is a nonempty closed convex set in a
finite-dimensional real inner product space and `h` is a `k`-contraction (`0 ≤ k < 1`), there is
`q ∈ K` with `⟪h q - q, p - q⟫ ≤ 0` for all `p ∈ K`, i.e. `q = P_K (h q)`. -/
theorem exists_viscosity_point {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) {h : E → E} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hh : ∀ x y, ‖h x - h y‖ ≤ k * ‖x - y‖) :
    ∃ q ∈ K, ∀ p ∈ K, ⟪h q - q, p - q⟫ ≤ 0 := by
  have hex := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv
  choose P hPK hPmin using hex
  have hPvi : ∀ u, ∀ w ∈ K, ⟪u - P u, w - P u⟫ ≤ 0 := fun u =>
    (norm_eq_iInf_iff_real_inner_le_zero hcv (hPK u)).1 (hPmin u)
  have hPne : ∀ u v, ‖P u - P v‖ ≤ ‖u - v‖ := by
    intro u v
    have h1 := hPvi u (P v) (hPK v)
    have h2 := hPvi v (P u) (hPK u)
    have hsum : ‖P u - P v‖ ^ 2 ≤ ⟪u - v, P u - P v⟫ := by
      have e : ⟪u - P u, P v - P u⟫ + ⟪v - P v, P u - P v⟫ =
          ‖P u - P v‖ ^ 2 - ⟪u - v, P u - P v⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm]
        ring
      linarith
    exact le_of_sq_le_mul (norm_nonneg _)
      (hsum.trans (real_inner_le_norm _ _))
  have hcontr : ContractingWith (Real.toNNReal k) (P ∘ h) := by
    refine ⟨Real.toNNReal_lt_one.2 hk1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Real.coe_toNNReal k hk0, dist_eq_norm, dist_eq_norm]
    exact (hPne _ _).trans (hh a b)
  set q := ContractingWith.fixedPoint (P ∘ h) hcontr
  have hq : P (h q) = q := ContractingWith.fixedPoint_isFixedPt hcontr
  refine ⟨q, hq ▸ hPK (h q), fun p hp => ?_⟩
  have := hPvi (h q) p hp
  rwa [hq] at this

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of the viscosity limit.** If `h` is a `k`-contraction with `k < 1` and both
`q, q' ∈ K` satisfy `⟪h q - q, p - q⟫ ≤ 0` for all `p ∈ K`, then `q = q'`
(since `(1 - k) ‖q - q'‖² ≤ 0`). -/
theorem viscosity_point_unique {K : Set E} {h : E → E} {k : ℝ} (hk1 : k < 1)
    (hh : ∀ x y, ‖h x - h y‖ ≤ k * ‖x - y‖) {q q' : E} (hq : q ∈ K) (hq' : q' ∈ K)
    (hvi : ∀ p ∈ K, ⟪h q - q, p - q⟫ ≤ 0) (hvi' : ∀ p ∈ K, ⟪h q' - q', p - q'⟫ ≤ 0) :
    q = q' := by
  have h1 := hvi q' hq'
  have h2 := hvi' q hq
  have e : ⟪h q - q, q' - q⟫ + ⟪h q' - q', q - q'⟫ =
      ‖q - q'‖ ^ 2 - ⟪h q - h q', q - q'⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  have hcs : ⟪h q - h q', q - q'⟫ ≤ k * ‖q - q'‖ ^ 2 := by
    calc ⟪h q - h q', q - q'⟫ ≤ ‖h q - h q'‖ * ‖q - q'‖ := real_inner_le_norm _ _
      _ ≤ k * ‖q - q'‖ * ‖q - q'‖ := mul_le_mul_of_nonneg_right (hh _ _) (norm_nonneg _)
      _ = k * ‖q - q'‖ ^ 2 := by ring
  have hsq : (1 - k) * ‖q - q'‖ ^ 2 ≤ 0 := by nlinarith
  have hz : ‖q - q'‖ ^ 2 ≤ 0 := by
    by_contra hpos
    have := mul_pos (by linarith : (0 : ℝ) < 1 - k) (not_le.1 hpos)
    linarith
  have : ‖q - q'‖ = 0 := by nlinarith [norm_nonneg (q - q')]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

omit [FiniteDimensional ℝ E] in
/-- `‖a • u + (1 - a) • v‖ ≤ a ‖u‖ + (1 - a) ‖v‖` for `a ∈ [0, 1]`. -/
private lemma norm_comb_le (u v : E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖a • u + (1 - a) • v‖ ≤ a * ‖u‖ + (1 - a) * ‖v‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
    abs_of_nonneg (by linarith : 0 ≤ 1 - a)]

/-- **Viscosity approximation theorem (finite dimension).** Let `E` be a finite-dimensional real
inner product space, `T : E → E` nonexpansive with a fixed point, and `h : E → E` a contraction,
`‖h x - h y‖ ≤ k ‖x - y‖` with `0 ≤ k < 1`. Let `x (n+1) = α n • h (x n) + (1 - α n) • T (x n)`
where `α n ∈ [0, 1]`, `α n → 0`, `∑ α n = ∞` (stated as `¬ Summable α`) and
`∑ |α (n+1) - α n| < ∞`. Then `x n` converges to the fixed point `q` of `T` characterised by
`⟪h q - q, p - q⟫ ≤ 0` for all fixed points `p`.

Source: H.-K. Xu, J. Math. Anal. Appl. 298 (2004) 279–291, Theorem 2.2 (Hilbert-space version;
here the finite-dimensional case, with `α n ∈ [0, 1]` in place of `(0, 1)`)
(citation to be verified). -/
theorem viscosity_converges {T h : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hh : ∀ x y, ‖h x - h y‖ ≤ k * ‖x - y‖) {α : ℕ → ℝ} (hα0 : ∀ n, 0 ≤ α n)
    (hα1 : ∀ n, α n ≤ 1) (hαlim : Tendsto α atTop (𝓝 0)) (hαs : ¬ Summable α)
    (hαv : Summable fun n => |α (n + 1) - α n|) {x : ℕ → E}
    (hx : ∀ n, x (n + 1) = α n • h (x n) + (1 - α n) • T (x n)) :
    ∃ q, T q = q ∧ (∀ p, T p = p → ⟪h q - q, p - q⟫ ≤ 0) ∧ Tendsto x atTop (𝓝 q) := by
  have hTc := continuous_of_nonexpansive hT
  obtain ⟨q, hqF, hqvi⟩ := exists_viscosity_point (K := {p | T p = p}) hFix
    (isClosed_fixedPoints hTc) (convex_fixedPoints hT) hk0 hk1 hh
  have hq : T q = q := hqF
  refine ⟨q, hq, hqvi, ?_⟩
  have h1k : 0 < 1 - k := by linarith
  have hγ1 : ∀ n, (1 - k) * α n ≤ 1 := fun n => by nlinarith [hα0 n, hα1 n]
  have hhq : ∀ z, ‖h z - q‖ ≤ k * ‖z - q‖ + ‖h q - q‖ := fun z =>
    calc ‖h z - q‖ = ‖(h z - h q) + (h q - q)‖ := by congr 1; abel
      _ ≤ ‖h z - h q‖ + ‖h q - q‖ := norm_add_le _ _
      _ ≤ k * ‖z - q‖ + ‖h q - q‖ := by gcongr; exact hh _ _
  have hTq : ∀ z, ‖T z - q‖ ≤ ‖z - q‖ := fun z => by simpa [hq] using hT z q
  -- Step 1: the iterates are bounded
  set B := max ‖x 0 - q‖ (‖h q - q‖ / (1 - k)) with hB
  have hB2 : ‖h q - q‖ ≤ (1 - k) * B := by
    have : ‖h q - q‖ / (1 - k) ≤ B := le_max_right _ _
    rw [div_le_iff₀ h1k] at this
    linarith
  have hbdd : ∀ n, ‖x n - q‖ ≤ B := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have e : x (n + 1) - q = α n • (h (x n) - q) + (1 - α n) • (T (x n) - q) := by
        rw [hx n]; module
      rw [e]
      refine (norm_comb_le _ _ (hα0 n) (hα1 n)).trans ?_
      have a1 := mul_le_mul_of_nonneg_left (hhq (x n)) (hα0 n)
      have a2 := mul_le_mul_of_nonneg_left (hTq (x n)) (by linarith [hα1 n] : 0 ≤ 1 - α n)
      have a3 := mul_le_mul_of_nonneg_left ih (mul_nonneg (hα0 n) hk0)
      have a4 := mul_le_mul_of_nonneg_left hB2 (hα0 n)
      have a5 := mul_le_mul_of_nonneg_left ih (by linarith [hα1 n] : 0 ≤ 1 - α n)
      nlinarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbdd 0)
  set M := k * B + ‖h q - q‖ + B with hM_def
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ n, ‖h (x n) - T (x n)‖ ≤ M := fun n => by
    calc ‖h (x n) - T (x n)‖ = ‖(h (x n) - q) - (T (x n) - q)‖ := by congr 1; abel
      _ ≤ ‖h (x n) - q‖ + ‖T (x n) - q‖ := norm_sub_le _ _
      _ ≤ (k * ‖x n - q‖ + ‖h q - q‖) + ‖x n - q‖ := add_le_add (hhq _) (hTq _)
      _ ≤ M := by nlinarith [hbdd n]
  -- Step 2: asymptotic regularity `‖x (n+1) - x n‖ → 0` (Xu's lemma)
  have hreg : Tendsto (fun n => ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    refine xu_lemma (γ := fun n => (1 - k) * α (n + 1)) (b := fun _ => 0)
      (c := fun n => |α (n + 1) - α n| * M) (fun n => norm_nonneg _)
      (fun n => mul_nonneg h1k.le (hα0 _)) (fun n => hγ1 _) ?_
      (fun ε hε => Eventually.of_forall fun _ => hε.le)
      (fun n => mul_nonneg (abs_nonneg _) hM0) (hαv.mul_right M) (fun n => ?_)
    · intro hs
      exact hαs ((summable_nat_add_iff 1).1 ((summable_mul_left_iff h1k.ne').1 hs))
    · have e : x (n + 1 + 1) - x (n + 1) = α (n + 1) • (h (x (n + 1)) - h (x n)) +
          (1 - α (n + 1)) • (T (x (n + 1)) - T (x n)) +
            (α (n + 1) - α n) • (h (x n) - T (x n)) := by
        rw [hx (n + 1), hx n]; module
      rw [e]
      have n1 : ‖α (n + 1) • (h (x (n + 1)) - h (x n))‖ ≤
          α (n + 1) * (k * ‖x (n + 1) - x n‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα0 _)]
        exact mul_le_mul_of_nonneg_left (hh _ _) (hα0 _)
      have n2 : ‖(1 - α (n + 1)) • (T (x (n + 1)) - T (x n))‖ ≤
          (1 - α (n + 1)) * ‖x (n + 1) - x n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hα1 (n + 1)])]
        exact mul_le_mul_of_nonneg_left (hT _ _) (by linarith [hα1 (n + 1)])
      have n3 : ‖(α (n + 1) - α n) • (h (x n) - T (x n))‖ ≤ |α (n + 1) - α n| * M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
      have tri : ‖α (n + 1) • (h (x (n + 1)) - h (x n)) +
          (1 - α (n + 1)) • (T (x (n + 1)) - T (x n)) +
            (α (n + 1) - α n) • (h (x n) - T (x n))‖ ≤
          ‖α (n + 1) • (h (x (n + 1)) - h (x n))‖ +
            ‖(1 - α (n + 1)) • (T (x (n + 1)) - T (x n))‖ +
              ‖(α (n + 1) - α n) • (h (x n) - T (x n))‖ := norm_add₃_le
      nlinarith
  -- Step 3: `x n - T (x n) → 0`
  have hxT : Tendsto (fun n => x n - T (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖x (n + 1) - x n‖ + α n * M) (fun n => ?_)
      (by simpa using hreg.add (hαlim.mul_const M))
    have e : x n - T (x n) = (x n - x (n + 1)) + α n • (h (x n) - T (x n)) := by
      rw [hx n]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_sub_rev _ _)) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα0 n)]
    exact mul_le_mul_of_nonneg_left (hM n) (hα0 n)
  -- Step 4: `limsup ⟪h q - q, x n - q⟫ ≤ 0`
  have hlimsup : ∀ ε > 0, ∀ᶠ n in atTop, ⟪h q - q, x n - q⟫ ≤ ε := by
    intro ε hε
    by_contra hcon
    rw [not_eventually] at hcon
    set S := Metric.closedBall q B ∩ {z | ε ≤ ⟪h q - q, z - q⟫} with hS_def
    have hS : ∃ᶠ n in atTop, x n ∈ S := hcon.mono fun n hn =>
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hbdd n, (not_le.1 hn).le⟩
    have hScl : IsClosed S := Metric.isClosed_closedBall.inter
      (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
    obtain ⟨z, hzS, ψ, hψ, hz⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_closedBall.subset Set.inter_subset_left) hS
    rw [hScl.closure_eq] at hzS
    have hz1 : Tendsto (fun j => x (ψ j) - T (x (ψ j))) atTop (𝓝 (z - T z)) :=
      hz.sub ((hTc.tendsto z).comp hz)
    have hz2 : Tendsto (fun j => x (ψ j) - T (x (ψ j))) atTop (𝓝 0) :=
      hxT.comp hψ.tendsto_atTop
    have hTz : T z = z := (sub_eq_zero.1 (tendsto_nhds_unique hz1 hz2)).symm
    have h1 : ε ≤ ⟪h q - q, z - q⟫ := hzS.2
    have h2 := hqvi z hTz
    linarith
  -- Step 5: `‖x n - q‖² → 0` (Xu's lemma again)
  have hfin : Tendsto (fun n => ‖x n - q‖ ^ 2) atTop (𝓝 0) := by
    refine xu_lemma (γ := fun n => (1 - k) * α n)
      (b := fun n => 2 * ⟪h q - q, x (n + 1) - q⟫ / (1 - k)) (c := fun _ => 0)
      (fun n => sq_nonneg _) (fun n => mul_nonneg h1k.le (hα0 n)) hγ1 ?_ ?_ (fun _ => le_rfl)
      summable_zero (fun n => ?_)
    · intro hs
      exact hαs ((summable_mul_left_iff h1k.ne').1 hs)
    · intro ε hε
      have := (tendsto_add_atTop_nat 1).eventually (hlimsup (ε * (1 - k) / 2) (by positivity))
      filter_upwards [this] with n hn
      rw [div_le_iff₀ h1k]
      linarith
    · set u := α n • (h (x n) - h q) + (1 - α n) • (T (x n) - q) with hu
      set v := α n • (h q - q) with hv
      have e : x (n + 1) - q = u + v := by rw [hx n, hu, hv]; module
      have hu_le : ‖u‖ ≤ (1 - (1 - k) * α n) * ‖x n - q‖ := by
        refine (norm_comb_le _ _ (hα0 n) (hα1 n)).trans ?_
        have a1 := mul_le_mul_of_nonneg_left (hh (x n) q) (hα0 n)
        have a2 := mul_le_mul_of_nonneg_left (hTq (x n)) (by linarith [hα1 n] : 0 ≤ 1 - α n)
        nlinarith
      have hc0 : 0 ≤ 1 - (1 - k) * α n := by linarith [hγ1 n]
      have hc1 : 1 - (1 - k) * α n ≤ 1 := by nlinarith [hα0 n]
      have hu_sq : ‖u‖ ^ 2 ≤ (1 - (1 - k) * α n) * ‖x n - q‖ ^ 2 := by
        have h1 : ‖u‖ ^ 2 ≤ ((1 - (1 - k) * α n) * ‖x n - q‖) ^ 2 := by gcongr
        have h2 : ((1 - (1 - k) * α n) * ‖x n - q‖) ^ 2 ≤
            (1 - (1 - k) * α n) * ‖x n - q‖ ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        exact h1.trans h2
      have hsq : ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ⟪v, u + v⟫ := by
        rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]
        nlinarith [sq_nonneg ‖v‖]
      have hinner : ⟪v, u + v⟫ = α n * ⟪h q - q, x (n + 1) - q⟫ := by
        rw [← e, hv, real_inner_smul_left]
      have hdiv : (1 - k) * α n * (2 * ⟪h q - q, x (n + 1) - q⟫ / (1 - k)) =
          2 * (α n * ⟪h q - q, x (n + 1) - q⟫) := by
        field_simp
      have hsq' : ‖x (n + 1) - q‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * (α n * ⟪h q - q, x (n + 1) - q⟫) := by
        rw [hinner, ← e] at hsq
        exact hsq
      rw [hdiv]
      linarith
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_norm_sq hfin)

end FixLean
