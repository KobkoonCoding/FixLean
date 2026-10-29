import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Module
import FixLean.AlvarezAttouch

/-!
# Convergence of the inertial Krasnoselskii–Mann iteration (finite dimension)

Let `E` be a finite-dimensional real inner product space and `T : E → E` nonexpansive with a
fixed point. The inertial Krasnoselskii–Mann iteration is
`w n = x (n+1) + α n • (x (n+1) - x n)`, `x (n+2) = (1 - λ n) • w n + λ n • T (w n)`.
Under `0 ≤ α n ≤ ᾱ < 1`, `0 < λ_lo ≤ λ n ≤ λ_hi < 1` and `∑ α n ‖x (n+1) - x n‖² < ∞`,
the iterates converge to a fixed point of `T`.

Source: Adapted from P.-E. Maingé, *Convergence theorems for inertial KM-type algorithms*,
J. Comput. Appl. Math. 219(1) (2008) 223–236, Section 3 (weak-convergence theorem for inertial KM
with a family `(T_k)`; here `T_k ≡ T`, finite dimension, where weak and norm convergence
coincide; theorem number to be checked against the published paper).
-/

open Filter Topology

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖u + a • (u - v)‖² = (1 + a)‖u‖² - a‖v‖² + a(1 + a)‖u - v‖²`. -/
lemma norm_sq_inertial (u v : E) (a : ℝ) :
    ‖u + a • (u - v)‖ ^ 2 = (1 + a) * ‖u‖ ^ 2 - a * ‖v‖ ^ 2 + a * (1 + a) * ‖u - v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
  ring

/-- `‖(1 - t) • u + t • v‖² = (1 - t)‖u‖² + t‖v‖² - t(1 - t)‖u - v‖²`. -/
lemma norm_sq_convex_comb (u v : E) (t : ℝ) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
  ring

omit [InnerProductSpace ℝ E] in
/-- A sequence whose squared norms tend to `0` tends to `0`. -/
lemma tendsto_zero_of_norm_sq {v : ℕ → E} (h : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this

/-- One step of the inertial KM iteration around a fixed point `p`:
`φ (n+2) - φ (n+1) ≤ α n (φ (n+1) - φ n) + α n (1 + α n) ‖x (n+1) - x n‖²
  - λ n (1 - λ n) ‖w n - T (w n)‖²`, where `φ n = ‖x n - p‖²`. -/
lemma inertial_km_step {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {p : E} (hp : T p = p)
    {x w : ℕ → E} {α lam : ℕ → ℝ} (hl0 : ∀ n, 0 ≤ lam n)
    (hw : ∀ n, w n = x (n + 1) + α n • (x (n + 1) - x n))
    (hx : ∀ n, x (n + 2) = (1 - lam n) • w n + lam n • T (w n)) (n : ℕ) :
    ‖x (n + 2) - p‖ ^ 2 - ‖x (n + 1) - p‖ ^ 2 ≤
      α n * (‖x (n + 1) - p‖ ^ 2 - ‖x n - p‖ ^ 2) + α n * (1 + α n) * ‖x (n + 1) - x n‖ ^ 2
        - lam n * (1 - lam n) * ‖w n - T (w n)‖ ^ 2 := by
  have h1 : x (n + 2) - p = (1 - lam n) • (w n - p) + lam n • (T (w n) - p) := by
    rw [hx n]; module
  have h2 : w n - p = (x (n + 1) - p) + α n • (x (n + 1) - x n) := by
    rw [hw n]; module
  have hTw : ‖T (w n) - p‖ ≤ ‖w n - p‖ := by simpa [hp] using hT (w n) p
  have e1 := norm_sq_convex_comb (w n - p) (T (w n) - p) (lam n)
  have e2 := norm_sq_inertial (x (n + 1) - p) (x n - p) (α n)
  rw [show (w n - p) - (T (w n) - p) = w n - T (w n) by abel, ← h1] at e1
  rw [show (x (n + 1) - p) - (x n - p) = x (n + 1) - x n by abel, ← h2] at e2
  have hsq : ‖T (w n) - p‖ ^ 2 ≤ ‖w n - p‖ ^ 2 := by gcongr
  have h3 : lam n * ‖T (w n) - p‖ ^ 2 ≤ lam n * ‖w n - p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (hl0 n)
  nlinarith

variable [FiniteDimensional ℝ E]

/-- **Inertial Krasnoselskii–Mann theorem (finite dimension).** Let `E` be a finite-dimensional
real inner product space and `T : E → E` nonexpansive (`‖T x - T y‖ ≤ ‖x - y‖`) with at least
one fixed point. Let `x : ℕ → E` satisfy
`x (n+2) = (1 - λ n) • w n + λ n • T (w n)` with `w n = x (n+1) + α n • (x (n+1) - x n)`, where
* `0 ≤ α n ≤ ᾱ < 1`,
* `0 < λ_lo ≤ λ n ≤ λ_hi < 1` (that is, `0 < inf λ n ≤ sup λ n < 1`),
* `∑ α n ‖x (n+1) - x n‖² < ∞`.

Then `x n` converges to a fixed point of `T`.

Source: Adapted from P.-E. Maingé, *Convergence theorems for inertial KM-type algorithms*,
J. Comput. Appl. Math. 219(1) (2008) 223–236, Section 3 (weak-convergence theorem for inertial KM
with a family `(T_k)`; here `T_k ≡ T`, finite dimension, where weak and norm convergence
coincide; theorem number to be checked against the published paper).
Indices are shifted by one: our `α n, λ n, x (n+1), x n` are Maingé's `α_{n+1}, λ_{n+1}, x_{n+1}, x_n`. -/
theorem inertial_km_converges {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {x : ℕ → E} {α lam : ℕ → ℝ} {αbar lo hi : ℝ}
    (hα0 : ∀ n, 0 ≤ α n) (hα : ∀ n, α n ≤ αbar) (hαbar : αbar < 1)
    (hlo : 0 < lo) (hlam_lo : ∀ n, lo ≤ lam n) (hlam_hi : ∀ n, lam n ≤ hi) (hhi : hi < 1)
    (hx : ∀ n, x (n + 2) = (1 - lam n) • (x (n + 1) + α n • (x (n + 1) - x n)) +
      lam n • T (x (n + 1) + α n • (x (n + 1) - x n)))
    (hsum : Summable fun n => α n * ‖x (n + 1) - x n‖ ^ 2) :
    ∃ q, T q = q ∧ Tendsto x atTop (𝓝 q) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → E, ∀ n, w n = x (n + 1) + α n • (x (n + 1) - x n) :=
    ⟨_, fun _ => rfl⟩
  have hx' : ∀ n, x (n + 2) = (1 - lam n) • w n + lam n • T (w n) := fun n => by
    rw [hx n, hw n]
  have hα1 : ∀ n, α n ≤ 1 := fun n => (hα n).trans hαbar.le
  have hl0 : ∀ n, 0 ≤ lam n := fun n => hlo.le.trans (hlam_lo n)
  have hR0 : ∀ n, 0 ≤ lam n * (1 - lam n) * ‖w n - T (w n)‖ ^ 2 := fun n =>
    mul_nonneg (mul_nonneg (hl0 n) (by linarith [hlam_hi n])) (sq_nonneg _)
  -- the perturbation `δ n = α n (1 + α n) ‖x (n+1) - x n‖²` is summable
  have hδ0 : ∀ n, 0 ≤ α n * (1 + α n) * ‖x (n + 1) - x n‖ ^ 2 := fun n =>
    mul_nonneg (mul_nonneg (hα0 n) (by linarith [hα0 n])) (sq_nonneg _)
  have hδs : Summable fun n => α n * (1 + α n) * ‖x (n + 1) - x n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le hδ0 (fun n => ?_) (hsum.mul_left 2)
    have h := mul_nonneg (mul_nonneg (hα0 n) (sq_nonneg ‖x (n + 1) - x n‖))
      (by linarith [hα1 n] : (0 : ℝ) ≤ 1 - α n)
    nlinarith
  -- Fejér-type step: `‖x n - p‖²` converges for every fixed point `p` (Alvarez–Attouch)
  have hconv : ∀ p, T p = p → ∃ L, Tendsto (fun n => ‖x n - p‖ ^ 2) atTop (𝓝 L) := by
    intro p hp
    refine (alvarez_attouch (φ := fun n => ‖x n - p‖ ^ 2) (θ := α)
      (δ := fun n => α n * (1 + α n) * ‖x (n + 1) - x n‖ ^ 2)
      (fun n => sq_nonneg _) hδ0 hδs hα0 hα hαbar (fun n => ?_)).2
    have h1 := inertial_km_step hT hp hl0 hw hx' n
    have h2 := hR0 n
    linarith
  obtain ⟨p0, hp0⟩ := hFix
  obtain ⟨L0, hL0⟩ := hconv p0 hp0
  -- asymptotic regularity: `w n - T (w n) → 0`
  have hc : 0 < lo * (1 - hi) := mul_pos hlo (by linarith)
  have hRlim : Tendsto (fun n => ‖w n - T (w n)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖x (n + 1) - p0‖ ^ 2) atTop (𝓝 L0) :=
      hL0.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => ‖x (n + 2) - p0‖ ^ 2) atTop (𝓝 L0) :=
      hL0.comp (tendsto_add_atTop_nat 2)
    have hU := ((((h1.sub h2).add (h1.sub hL0).abs).add hδs.tendsto_atTop_zero).div_const
      (lo * (1 - hi)))
    rw [show (L0 - L0 + |L0 - L0| + 0) / (lo * (1 - hi)) = 0 by simp] at hU
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hU
    rw [le_div_iff₀ hc]
    have hstep := inertial_km_step hT hp0 hl0 hw hx' n
    have hcl : lo * (1 - hi) ≤ lam n * (1 - lam n) :=
      mul_le_mul (hlam_lo n) (by linarith [hlam_hi n]) (by linarith) (hl0 n)
    have hcR : lo * (1 - hi) * ‖w n - T (w n)‖ ^ 2 ≤ lam n * (1 - lam n) * ‖w n - T (w n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcl (sq_nonneg _)
    set y := ‖x (n + 1) - p0‖ ^ 2 - ‖x n - p0‖ ^ 2
    have hay : α n * y ≤ |y| :=
      (mul_le_mul_of_nonneg_left (le_abs_self y) (hα0 n)).trans
        (mul_le_of_le_one_left (abs_nonneg y) (hα1 n))
    linarith
  have hwT : Tendsto (fun n => w n - T (w n)) atTop (𝓝 0) := tendsto_zero_of_norm_sq hRlim
  -- the inertial correction vanishes: `w n - x (n+1) → 0`
  have hwx : Tendsto (fun n => w n - x (n + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_sq (squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
      hsum.tendsto_atTop_zero)
    rw [hw n, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hd := sq_nonneg ‖x (n + 1) - x n‖
    have : α n ^ 2 ≤ α n := by nlinarith [hα0 n, hα1 n]
    exact mul_le_mul_of_nonneg_right this hd
  -- boundedness and a convergent subsequence of `x (n+1)` (Bolzano–Weierstrass)
  obtain ⟨M, hM⟩ := hL0.bddAbove_range
  have hbdd : ∀ n, x (n + 1) ∈ Metric.closedBall p0 (M + 1) := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖x (n + 1) - p0‖ ^ 2 ≤ M := hM ⟨n + 1, rfl⟩
    nlinarith [sq_nonneg (‖x (n + 1) - p0‖ - 1), norm_nonneg (x (n + 1) - p0)]
  obtain ⟨q, -, ψ, hψ, hq⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  -- the cluster point is a fixed point
  have hTc : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa [dist_eq_norm] using hT a b).continuous
  have hwq : Tendsto (fun k => w (ψ k)) atTop (𝓝 q) := by
    simpa [Function.comp_def] using hq.add (hwx.comp hψt)
  have hlim1 : Tendsto (fun k => w (ψ k) - T (w (ψ k))) atTop (𝓝 (q - T q)) :=
    hwq.sub ((hTc.tendsto q).comp hwq)
  have hlim2 : Tendsto (fun k => w (ψ k) - T (w (ψ k))) atTop (𝓝 0) := hwT.comp hψt
  have hTq : T q = q := (sub_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)).symm
  -- `‖x n - q‖²` converges, and its limit is `0` along the subsequence
  obtain ⟨Lq, hLq⟩ := hconv q hTq
  have hsub1 : Tendsto (fun k => ‖x (ψ k + 1) - q‖ ^ 2) atTop (𝓝 Lq) :=
    hLq.comp ((tendsto_add_atTop_nat 1).comp hψt)
  have hsub2 : Tendsto (fun k => ‖x (ψ k + 1) - q‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hq.sub_const q).norm.pow 2)
  have hLq0 : Lq = 0 := tendsto_nhds_unique hsub1 hsub2
  rw [hLq0] at hLq
  exact ⟨q, hTq, tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_norm_sq hLq)⟩

end FixLean
