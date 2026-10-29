import FixLean.InertialKM
import FixLean.QuasiFejer
import FixLean.IVMSPA

/-!
# Convergence of TIMSPA (Janngam–Suantai–Wattanataweekul 2025, Theorem 3.1), finite dimension

Source: K. Janngam, S. Suantai, R. Wattanataweekul, *A novel fixed-point based two-step inertial
algorithm for convex minimization in deep learning data classification*, AIMS Mathematics 10(3)
(2025) 6209–6232, https://doi.org/10.3934/math.2025283, Algorithm 1 (TIMSPA), Lemmas 3.1–3.2 and
Theorem 3.1.

Algorithm 1 with `Tₙ ≡ T` reads, from `z₋₁, z₀, x₁`, for `n ≥ 1`:
`yₙ = (1 − βₙ)xₙ + βₙ T xₙ`, `zₙ = (1 − αₙ)yₙ + αₙ T yₙ`,
`xₙ₊₁ = zₙ + θₙ(zₙ − zₙ₋₁) + δₙ(zₙ₋₁ − zₙ₋₂)`, with `θₙ, δₙ` as in Step 2.

Index shift: sequences start at `0` here. `z 0, z 1, x 0` are the paper's `z₋₁, z₀, x₁`; our step
`n` is the paper's step `n + 1`, so our `y n, z (n+2), x (n+1)` are the paper's
`yₙ₊₁, zₙ₊₁, xₙ₊₂`.

Differences from the paper:
* finite-dimensional real inner product space `E`, so weak convergence is norm convergence;
* `Tₙ ≡ T` nonexpansive with `Fix T ≠ ∅` (the NST-condition (I) then holds trivially). This is a
  substantial specialisation: the paper covers a family `{Tₙ}` satisfying NST-condition (I);
* `timspa_converges` takes any `θₙ, δₙ` with `|θₙ| ‖zₙ − zₙ₋₁‖ ≤ τₙ` and
  `|δₙ| ‖zₙ₋₁ − zₙ₋₂‖ ≤ τₙ` (the paper's (3.3)); `timspa_converges_paper` uses the exact formulas
  of Step 2. `αₙ ∈ [0, 1]` is arbitrary, as in the paper.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖(1 - a) • u + a • v‖ ≤ (1 - a) ‖u‖ + a ‖v‖` for `a ∈ [0, 1]`. -/
private lemma norm_comb_le₃ (u v : E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖(1 - a) • u + a • v‖ ≤ (1 - a) * ‖u‖ + a * ‖v‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
    abs_of_nonneg (by linarith : 0 ≤ 1 - a)]

/-- (3.1) and the bound behind Lemma 3.1 (i) of the paper (with `Tₙ ≡ T`): for every fixed point
`p`, `‖y n − p‖ ≤ ‖x n − p‖` and `‖x (n+1) − p‖ ≤ ‖y n − p‖ + 2 τ n`, hence
`‖x (n+1) − p‖ ≤ ‖x n − p‖ + 2 τ n`. -/
lemma timspa_step {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {p : E} (hp : T p = p)
    {x y z : ℕ → E} {θ δ α β τ : ℕ → ℝ}
    (hα0 : ∀ n, 0 ≤ α n) (hα1 : ∀ n, α n ≤ 1) (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n ≤ 1)
    (hθ : ∀ n, |θ n| * ‖z (n + 2) - z (n + 1)‖ ≤ τ n)
    (hδ : ∀ n, |δ n| * ‖z (n + 1) - z n‖ ≤ τ n)
    (hy : ∀ n, y n = (1 - β n) • x n + β n • T (x n))
    (hz : ∀ n, z (n + 2) = (1 - α n) • y n + α n • T (y n))
    (hx : ∀ n, x (n + 1) = z (n + 2) + θ n • (z (n + 2) - z (n + 1)) +
      δ n • (z (n + 1) - z n)) (n : ℕ) :
    ‖y n - p‖ ≤ ‖x n - p‖ ∧ ‖x (n + 1) - p‖ ≤ ‖y n - p‖ + 2 * τ n := by
  have hTp : ∀ v, ‖T v - p‖ ≤ ‖v - p‖ := fun v => by simpa [hp] using hT v p
  have h1 : ‖y n - p‖ ≤ ‖x n - p‖ := by
    have e : y n - p = (1 - β n) • (x n - p) + β n • (T (x n) - p) := by rw [hy n]; module
    rw [e]
    refine (norm_comb_le₃ _ _ (hβ0 n) (hβ1 n)).trans ?_
    have := mul_le_mul_of_nonneg_left (hTp (x n)) (hβ0 n)
    linarith
  have h2 : ‖z (n + 2) - p‖ ≤ ‖y n - p‖ := by
    have e : z (n + 2) - p = (1 - α n) • (y n - p) + α n • (T (y n) - p) := by
      rw [hz n]; module
    rw [e]
    refine (norm_comb_le₃ _ _ (hα0 n) (hα1 n)).trans ?_
    have := mul_le_mul_of_nonneg_left (hTp (y n)) (hα0 n)
    linarith
  refine ⟨h1, ?_⟩
  have e : x (n + 1) - p = (z (n + 2) - p) + θ n • (z (n + 2) - z (n + 1)) +
      δ n • (z (n + 1) - z n) := by rw [hx n]; abel
  rw [e]
  have tri : ‖(z (n + 2) - p) + θ n • (z (n + 2) - z (n + 1)) + δ n • (z (n + 1) - z n)‖ ≤
      ‖z (n + 2) - p‖ + ‖θ n • (z (n + 2) - z (n + 1))‖ + ‖δ n • (z (n + 1) - z n)‖ :=
    norm_add₃_le
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at tri
  linarith [hθ n, hδ n]

variable [FiniteDimensional ℝ E]

/-- **Theorem 3.1 of Janngam–Suantai–Wattanataweekul (2025), finite dimension, `Tₙ ≡ T`.**
Let `T : E → E` be nonexpansive with `Fix T ≠ ∅`. Let
`y n = (1 − β n) • x n + β n • T (x n)`, `z (n+2) = (1 − α n) • y n + α n • T (y n)`,
`x (n+1) = z (n+2) + θ n • (z (n+2) − z (n+1)) + δ n • (z (n+1) − z n)`, with
`α n ∈ [0, 1]`, `τ n ≥ 0`, `|θ n| ‖z (n+2) − z (n+1)‖ ≤ τ n`, `|δ n| ‖z (n+1) − z n‖ ≤ τ n`, and
* (C1) `∑ τ n < ∞`;
* (C2) `0 < a₁ ≤ β n ≤ a₂ < 1`.

Then `x n` converges to a fixed point of `T`. -/
theorem timspa_converges {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {x y z : ℕ → E} {θ δ α β τ : ℕ → ℝ} {a₁ a₂ : ℝ}
    (hα0 : ∀ n, 0 ≤ α n) (hα1 : ∀ n, α n ≤ 1)
    (hτ0 : ∀ n, 0 ≤ τ n) (hC1 : Summable τ)
    (ha₁ : 0 < a₁) (hβlo : ∀ n, a₁ ≤ β n) (hβhi : ∀ n, β n ≤ a₂) (ha₂ : a₂ < 1)
    (hθ : ∀ n, |θ n| * ‖z (n + 2) - z (n + 1)‖ ≤ τ n)
    (hδ : ∀ n, |δ n| * ‖z (n + 1) - z n‖ ≤ τ n)
    (hy : ∀ n, y n = (1 - β n) • x n + β n • T (x n))
    (hz : ∀ n, z (n + 2) = (1 - α n) • y n + α n • T (y n))
    (hx : ∀ n, x (n + 1) = z (n + 2) + θ n • (z (n + 2) - z (n + 1)) +
      δ n • (z (n + 1) - z n)) :
    ∃ q, T q = q ∧ Tendsto x atTop (𝓝 q) := by
  have hβ0 : ∀ n, 0 ≤ β n := fun n => ha₁.le.trans (hβlo n)
  have hβ1 : ∀ n, β n ≤ 1 := fun n => (hβhi n).trans ha₂.le
  have hstep := fun p (hp : T p = p) =>
    timspa_step hT hp hα0 hα1 hβ0 hβ1 hθ hδ hy hz hx
  -- Lemma 3.1 (ii): `‖x n − p‖` converges for every fixed point `p`
  have hconv : ∀ p, T p = p → ∃ L, Tendsto (fun n => ‖x n - p‖) atTop (𝓝 L) := by
    intro p hp
    refine quasiFejer_converges (ε := fun _ => 0) (δ := fun n => 2 * τ n)
      (fun n => norm_nonneg _) (fun _ => le_rfl) summable_zero
      (fun n => by linarith [hτ0 n]) (hC1.mul_left 2) fun n => ?_
    have h := hstep p hp n
    linarith [h.1, h.2]
  obtain ⟨p₀, hp₀⟩ := hFix
  obtain ⟨a, ha⟩ := hconv p₀ hp₀
  have hτlim : Tendsto τ atTop (𝓝 0) := hC1.tendsto_atTop_zero
  -- (3.10): `‖y n − p₀‖ → a`
  have hya : Tendsto (fun n => ‖y n - p₀‖) atTop (𝓝 a) := by
    have hlow : Tendsto (fun n => ‖x (n + 1) - p₀‖ - 2 * τ n) atTop (𝓝 (a - 2 * 0)) :=
      (ha.comp (tendsto_add_atTop_nat 1)).sub (hτlim.const_mul 2)
    rw [mul_zero, sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow ha
      (fun n => by have h := (hstep p₀ hp₀ n).2; simp only; linarith)
      (fun n => (hstep p₀ hp₀ n).1)
  -- Lemma 3.2: `‖T x n − x n‖ → 0`, via (3.5)
  set m := a₁ * (1 - a₂) with hm
  have hm0 : 0 < m := mul_pos ha₁ (by linarith)
  have h35 : ∀ n, m * ‖x n - T (x n)‖ ^ 2 ≤ ‖x n - p₀‖ ^ 2 - ‖y n - p₀‖ ^ 2 := by
    intro n
    have e := norm_sq_convex_comb (x n - p₀) (T (x n) - p₀) (β n)
    rw [show (1 - β n) • (x n - p₀) + β n • (T (x n) - p₀) = y n - p₀ by rw [hy n]; module,
      show (x n - p₀) - (T (x n) - p₀) = x n - T (x n) by abel] at e
    have hTx : ‖T (x n) - p₀‖ ^ 2 ≤ ‖x n - p₀‖ ^ 2 := by
      gcongr; simpa [hp₀] using hT (x n) p₀
    have h1 := mul_le_mul_of_nonneg_left hTx (hβ0 n)
    have hbm : m ≤ β n * (1 - β n) :=
      mul_le_mul (hβlo n) (by linarith [hβhi n]) (by linarith) (hβ0 n)
    have h2 := mul_le_mul_of_nonneg_right hbm (sq_nonneg ‖x n - T (x n)‖)
    linarith
  have hdiff : Tendsto (fun n => (‖x n - p₀‖ ^ 2 - ‖y n - p₀‖ ^ 2) / m) atTop (𝓝 0) := by
    have := ((ha.pow 2).sub (hya.pow 2)).div_const m
    simpa using this
  have hR : Tendsto (fun n => ‖x n - T (x n)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _)
      (fun n => by rw [le_div_iff₀ hm0, mul_comm]; exact h35 n) hdiff
  have hxT : Tendsto (fun n => x n - T (x n)) atTop (𝓝 0) := tendsto_zero_of_norm_sq hR
  -- boundedness and a cluster point (Bolzano–Weierstrass)
  obtain ⟨M, hM⟩ := ha.bddAbove_range
  have hbdd : ∀ n, x n ∈ Metric.closedBall p₀ M := fun n => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hM ⟨n, rfl⟩
  obtain ⟨q, -, ψ, hψ, hq⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hTc : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa [dist_eq_norm] using hT a b).continuous
  have hl1 : Tendsto (fun k => x (ψ k) - T (x (ψ k))) atTop (𝓝 (q - T q)) :=
    hq.sub ((hTc.tendsto q).comp hq)
  have hl2 : Tendsto (fun k => x (ψ k) - T (x (ψ k))) atTop (𝓝 0) := hxT.comp hψt
  have hTq : T q = q := (sub_eq_zero.1 (tendsto_nhds_unique hl1 hl2)).symm
  -- the whole sequence converges to the cluster point (Opial-type argument)
  obtain ⟨Lq, hLq⟩ := hconv q hTq
  have hs1 : Tendsto (fun k => ‖x (ψ k) - q‖) atTop (𝓝 Lq) := hLq.comp hψt
  have hs2 : Tendsto (fun k => ‖x (ψ k) - q‖) atTop (𝓝 0) := by
    simpa using (hq.sub_const q).norm
  have hLq0 : Lq = 0 := tendsto_nhds_unique hs1 hs2
  rw [hLq0] at hLq
  exact ⟨q, hTq, tendsto_iff_norm_sub_tendsto_zero.2 hLq⟩

/-- **Theorem 3.1 of Janngam–Suantai–Wattanataweekul (2025) with the paper's `θₙ, δₙ`**, finite
dimension, `Tₙ ≡ T`. Same as `timspa_converges`, but with Step 2 of Algorithm 1:
`θₙ = min{μₙ, τₙ/‖zₙ − zₙ₋₁‖}` if `zₙ ≠ zₙ₋₁`, else `μₙ`;
`δₙ = max{−ρₙ, −τₙ/‖zₙ₋₁ − zₙ₋₂‖}` if `zₙ₋₁ ≠ zₙ₋₂`, else `−ρₙ`;
with `μₙ, ρₙ > 0` bounded and `τₙ ≥ 0`. The case splits are written with `‖·‖ = 0`, which is
equivalent to equality of the two points. -/
theorem timspa_converges_paper {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {x y z : ℕ → E} {θ δ α β τ μ ρ : ℕ → ℝ} {a₁ a₂ : ℝ}
    (hα0 : ∀ n, 0 ≤ α n) (hα1 : ∀ n, α n ≤ 1)
    (hμ0 : ∀ n, 0 < μ n) (_hμb : BddAbove (Set.range μ))
    (hρ0 : ∀ n, 0 < ρ n) (_hρb : BddAbove (Set.range ρ))
    (hτ0 : ∀ n, 0 ≤ τ n) (hC1 : Summable τ)
    (ha₁ : 0 < a₁) (hβlo : ∀ n, a₁ ≤ β n) (hβhi : ∀ n, β n ≤ a₂) (ha₂ : a₂ < 1)
    (hθdef : ∀ n, θ n = if ‖z (n + 2) - z (n + 1)‖ = 0 then μ n
      else min (μ n) (τ n / ‖z (n + 2) - z (n + 1)‖))
    (hδdef : ∀ n, δ n = if ‖z (n + 1) - z n‖ = 0 then -ρ n
      else max (-ρ n) (-τ n / ‖z (n + 1) - z n‖))
    (hy : ∀ n, y n = (1 - β n) • x n + β n • T (x n))
    (hz : ∀ n, z (n + 2) = (1 - α n) • y n + α n • T (y n))
    (hx : ∀ n, x (n + 1) = z (n + 2) + θ n • (z (n + 2) - z (n + 1)) +
      δ n • (z (n + 1) - z n)) :
    ∃ q, T q = q ∧ Tendsto x atTop (𝓝 q) := by
  have hθ : ∀ n, |θ n| * ‖z (n + 2) - z (n + 1)‖ ≤ τ n := fun n => by
    have h := theta_spec (hμ0 n).le (hτ0 n) (norm_nonneg (z (n + 2) - z (n + 1)))
    rw [hθdef n, abs_of_nonneg h.1]
    exact h.2
  have hδ : ∀ n, |δ n| * ‖z (n + 1) - z n‖ ≤ τ n := fun n => by
    have h := theta_spec (hρ0 n).le (hτ0 n) (norm_nonneg (z (n + 1) - z n))
    have e : δ n = -(if ‖z (n + 1) - z n‖ = 0 then ρ n
        else min (ρ n) (τ n / ‖z (n + 1) - z n‖)) := by
      rw [hδdef n]
      split_ifs
      · rfl
      · rw [neg_div, max_neg_neg]
    rw [e, abs_neg, abs_of_nonneg h.1]
    exact h.2
  exact timspa_converges hT hFix hα0 hα1 hτ0 hC1 ha₁ hβlo hβhi ha₂ hθ hδ hy hz hx

end FixLean
