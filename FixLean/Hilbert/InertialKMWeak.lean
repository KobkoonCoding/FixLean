import FixLean.Hilbert.Opial
import FixLean.Hilbert.Demiclosed
import FixLean.InertialKM

/-!
# Weak convergence of the inertial Krasnoselskii–Mann iteration in a real Hilbert space

The Hilbert-space version of `inertial_km_converges` (`FixLean/InertialKM.lean`): same iteration
and the same hypotheses, but `H` is an arbitrary real Hilbert space and the conclusion is weak
convergence (`WeakTendsto`) to a fixed point of `T` (`inertial_km_weak_converges`).

The Fejér-type part and asymptotic regularity are copied from the finite-dimensional proof; the
finite-dimensional Bolzano–Weierstrass end is replaced by the demiclosedness principle
(`demiclosed`) and Opial's lemma (`opial`), applied to the shifted sequence `x (n+1)`.

Source: P.-E. Maingé, *Convergence theorems for inertial KM-type algorithms*, J. Comput. Appl.
Math. 219(1) (2008) 223–236, Section 3 (weak-convergence theorem for inertial KM with a family
`(T_k)`; here `T_k ≡ T`; theorem number to be checked against the published paper).
Indices are shifted by one as in `inertial_km_converges`.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A weakly convergent sequence plus a norm-null sequence converges weakly to the same limit. -/
lemma WeakTendsto.add_tendsto_zero {u v : ℕ → H} {q : H} (hu : WeakTendsto u q)
    (hv : Tendsto v atTop (𝓝 0)) : WeakTendsto (fun n => u n + v n) q := fun y => by
  have h := (hu y).add ((weakTendsto_of_tendsto hv) y)
  simpa [inner_add_left] using h

/-- **Inertial Krasnoselskii–Mann theorem, weak convergence (Hilbert space).** Let `H` be a real
Hilbert space and `T : H → H` nonexpansive with at least one fixed point. Let `x : ℕ → H` satisfy
`x (n+2) = (1 - λ n) • w n + λ n • T (w n)` with `w n = x (n+1) + α n • (x (n+1) - x n)`, where
* `0 ≤ α n ≤ ᾱ < 1`,
* `0 < λ_lo ≤ λ n ≤ λ_hi < 1`,
* `∑ α n ‖x (n+1) - x n‖² < ∞`.

Then `x n` converges weakly to a fixed point of `T`. -/
theorem inertial_km_weak_converges [CompleteSpace H] {T : H → H}
    (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {x : ℕ → H} {α lam : ℕ → ℝ} {αbar lo hi : ℝ}
    (hα0 : ∀ n, 0 ≤ α n) (hα : ∀ n, α n ≤ αbar) (hαbar : αbar < 1)
    (hlo : 0 < lo) (hlam_lo : ∀ n, lo ≤ lam n) (hlam_hi : ∀ n, lam n ≤ hi) (hhi : hi < 1)
    (hx : ∀ n, x (n + 2) = (1 - lam n) • (x (n + 1) + α n • (x (n + 1) - x n)) +
      lam n • T (x (n + 1) + α n • (x (n + 1) - x n)))
    (hsum : Summable fun n => α n * ‖x (n + 1) - x n‖ ^ 2) :
    ∃ q, T q = q ∧ WeakTendsto x q := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → H, ∀ n, w n = x (n + 1) + α n • (x (n + 1) - x n) :=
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
  -- Opial's lemma for the shifted sequence `y n = x (n+1)` with `C = Fix T`
  have hconv' : ∀ p ∈ {p | T p = p}, ∃ r, Tendsto (fun n => ‖x (n + 1) - p‖) atTop (𝓝 r) := by
    intro p hp
    obtain ⟨L, hL⟩ := hconv p hp
    refine ⟨Real.sqrt L, ?_⟩
    have := ((Real.continuous_sqrt.tendsto L).comp hL).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  obtain ⟨q, hq, hw⟩ := opial (x := fun n => x (n + 1)) ⟨p0, hp0⟩ hconv' fun q φ hφ hqφ => by
    -- a weak cluster point `q` of `x (n+1)` is also one of `w`, hence a fixed point
    have hψt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hwq : WeakTendsto (fun k => w (φ k)) q := by
      have h := hqφ.add_tendsto_zero (hwx.comp hψt)
      simpa [Function.comp_def] using h
    exact demiclosed hT hwq (hwT.comp hψt)
  refine ⟨q, hq, fun y => ?_⟩
  exact (tendsto_add_atTop_iff_nat 1).1 (hw y)

end FixLean
