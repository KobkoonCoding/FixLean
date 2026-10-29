import FixLean.MTIVA
import FixLean.IVMSPAFamily

/-!
# MTIVA for a family of nonexpansive maps (Wattanataweekul–Janngam–Suantai 2023, Theorem 1)

Source: R. Wattanataweekul, K. Janngam, S. Suantai, *A Novel Two-Step Inertial Viscosity
Algorithm for Bilevel Optimization Problems Applied to Image Recovery*, Mathematics 11(16)
(2023) 3518, https://doi.org/10.3390/math11163518, Algorithm 1 (MTIVA) and Theorem 1.

This file removes the restriction `Tₙ ≡ T` of `FixLean/MTIVA.lean`: `T : ℕ → E → E` is a family
of nonexpansive maps with `Γ := ⋂ₙ Fix Tₙ ≠ ∅` satisfying condition (Z) (`ZCondition`, in its
finite-dimensional form with norm cluster points, as in `FixLean/IVMSPAFamily.lean`; the paper
uses weak cluster points). As there, (Z) is applied only
to full sequences: `z ∘ φ` is extended by `q ∈ Γ` off the range of `φ`.

Index shift as in `mtiva_converges` (our step `n` is the paper's step `n + 1`, and our `Tₙ` is
the paper's `Tₙ₊₁`). Remaining differences: finite dimension, `C = E`, `0 ≤ k < 1`, and
`mtiva_family_converges` allows any `ϑₙ, δₙ` with `|ϑₙ|‖xₙ − xₙ₋₁‖ ≤ τₙ`,
`|δₙ|‖xₙ₋₁ − xₙ₋₂‖ ≤ τₙ` (the paper's (13)–(14) in `mtiva_family_converges_paper`). The proof
uses `|δₙ|` in (19) (statement-audit finding 2).
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖(1 - a) • u + a • v‖ ≤ (1 - a) ‖u‖ + a ‖v‖` for `a ∈ [0, 1]`. -/
private lemma norm_comb_le₂ (u v : E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖(1 - a) • u + a • v‖ ≤ (1 - a) * ‖u‖ + a * ‖v‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
    abs_of_nonneg (by linarith : 0 ≤ 1 - a)]

variable [FiniteDimensional ℝ E]

/-- **Theorem 1 of Wattanataweekul–Janngam–Suantai (2023), finite dimension, family `{Tₙ}` with
condition (Z).** Let `Tₙ : E → E` be nonexpansive with `Γ = ⋂ₙ Fix Tₙ ≠ ∅` and condition (Z),
`F` a `k`-contraction (`0 ≤ k < 1`), and
`w n = x (n+2) + ϑ n • (x (n+2) − x (n+1)) + δ n • (x (n+1) − x n)`,
`z n = (1 − γ n) • Tₙ (w n) + γ n • F (w n)`, `x (n+3) = (1 − β n) • Tₙ (w n) + β n • Tₙ (z n)`,
with `τ n ≥ 0`, `|ϑ n| ‖x (n+2) − x (n+1)‖ ≤ τ n`, `|δ n| ‖x (n+1) − x n‖ ≤ τ n` and
(C1) `τ n / γ n → 0`, (C2) `0 < ε₁ ≤ β n ≤ ε₂ < 1`, (C3) `0 < γ n < 1`, `γ n → 0`, `∑ γ n = ∞`.
Then `x n → q` with `q ∈ Γ` and `⟪F q − q, p − q⟫ ≤ 0` for all `p ∈ Γ`. -/
theorem mtiva_family_converges {T : ℕ → E → E} {F : E → E}
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, ∀ n, T n p = p) (hZ : ZCondition T) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hF : ∀ x y, ‖F x - F y‖ ≤ k * ‖x - y‖)
    {x w z : ℕ → E} {ϑ δ β γ τ : ℕ → ℝ} {ε₁ ε₂ : ℝ}
    (hτ0 : ∀ n, 0 ≤ τ n) (hC1 : Tendsto (fun n => τ n / γ n) atTop (𝓝 0))
    (hε₁ : 0 < ε₁) (hβlo : ∀ n, ε₁ ≤ β n) (hβhi : ∀ n, β n ≤ ε₂) (hε₂ : ε₂ < 1)
    (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1) (hγlim : Tendsto γ atTop (𝓝 0))
    (hγs : ¬ Summable γ)
    (hϑ : ∀ n, |ϑ n| * ‖x (n + 2) - x (n + 1)‖ ≤ τ n)
    (hδ : ∀ n, |δ n| * ‖x (n + 1) - x n‖ ≤ τ n)
    (hw : ∀ n, w n = x (n + 2) + ϑ n • (x (n + 2) - x (n + 1)) + δ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - γ n) • T n (w n) + γ n • F (w n))
    (hx : ∀ n, x (n + 3) = (1 - β n) • T n (w n) + β n • T n (z n)) :
    ∃ q, (∀ n, T n q = q) ∧ (∀ p, (∀ n, T n p = p) → ⟪F q - q, p - q⟫ ≤ 0) ∧
      Tendsto x atTop (𝓝 q) := by
  have hK : {p : E | ∀ n, T n p = p} = ⋂ n, {p | T n p = p} := by ext; simp
  have hKcl : IsClosed {p : E | ∀ n, T n p = p} := by
    rw [hK]
    exact isClosed_iInter fun n => isClosed_fixedPoints (continuous_of_nonexpansive (hT n))
  have hKcv : Convex ℝ {p : E | ∀ n, T n p = p} := by
    rw [hK]; exact convex_iInter fun n => convex_fixedPoints (hT n)
  obtain ⟨q, hqF, hqvi⟩ := exists_viscosity_point (K := {p | ∀ n, T n p = p}) hFix
    hKcl hKcv hk0 hk1 hF
  have hq : ∀ n, T n q = q := hqF
  refine ⟨q, hq, hqvi, ?_⟩
  have h1k : 0 < 1 - k := by linarith
  have hγ0' : ∀ n, 0 ≤ γ n := fun n => (hγ0 n).le
  have hγ1' : ∀ n, γ n ≤ 1 := fun n => (hγ1 n).le
  have hb0 : ∀ n, 0 ≤ β n := fun n => hε₁.le.trans (hβlo n)
  have hb1 : ∀ n, β n ≤ 1 := fun n => (hβhi n).trans hε₂.le
  have ht0 : ∀ n, 0 ≤ β n * (1 - k) * γ n := fun n =>
    mul_nonneg (mul_nonneg (hb0 n) h1k.le) (hγ0' n)
  have ht1 : ∀ n, β n * (1 - k) * γ n ≤ 1 := fun n => by
    have h1 : β n * (1 - k) ≤ 1 :=
      (mul_le_mul (hb1 n) (by linarith : 1 - k ≤ 1) h1k.le zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h1 (hγ1' n) (hγ0' n) zero_le_one).trans_eq (one_mul 1)
  have hFq : ∀ v, ‖F v - q‖ ≤ k * ‖v - q‖ + ‖F q - q‖ := fun v =>
    calc ‖F v - q‖ = ‖(F v - F q) + (F q - q)‖ := by congr 1; abel
      _ ≤ ‖F v - F q‖ + ‖F q - q‖ := norm_add_le _ _
      _ ≤ k * ‖v - q‖ + ‖F q - q‖ := by gcongr; exact hF _ _
  have hTq : ∀ m v, ‖T m v - q‖ ≤ ‖v - q‖ := fun m v => by simpa [hq m] using hT m v q
  set s := ‖F q - q‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  -- `τ n ≤ M γ n` and `τ n ≤ M`
  obtain ⟨M, hM⟩ := hC1.bddAbove_range
  have hτM : ∀ n, τ n ≤ M * γ n := fun n => by
    have := hM ⟨n, rfl⟩
    rwa [div_le_iff₀ (hγ0 n)] at this
  have hM0 : 0 ≤ M := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) (hγ0 0)
    linarith [hτM 0, hτ0 0]
  have hτle : ∀ n, τ n ≤ M := fun n => (hτM n).trans (mul_le_of_le_one_right hM0 (hγ1' n))
  -- norm estimates along one iteration
  have hwq : ∀ n, ‖w n - q‖ ≤ ‖x (n + 2) - q‖ + 2 * τ n := by
    intro n
    have e : w n - q = (x (n + 2) - q) + ϑ n • (x (n + 2) - x (n + 1)) +
        δ n • (x (n + 1) - x n) := by rw [hw n]; abel
    rw [e]
    have tri : ‖(x (n + 2) - q) + ϑ n • (x (n + 2) - x (n + 1)) + δ n • (x (n + 1) - x n)‖ ≤
        ‖x (n + 2) - q‖ + ‖ϑ n • (x (n + 2) - x (n + 1))‖ + ‖δ n • (x (n + 1) - x n)‖ :=
      norm_add₃_le
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at tri
    linarith [hϑ n, hδ n]
  have hzq : ∀ n, ‖z n - q‖ ≤ (1 - (1 - k) * γ n) * ‖w n - q‖ + γ n * s := by
    intro n
    have e : z n - q = (1 - γ n) • (T n (w n) - q) + γ n • (F (w n) - q) := by rw [hz n]; module
    rw [e]
    refine (norm_comb_le₂ _ _ (hγ0' n) (hγ1' n)).trans ?_
    have a1 := mul_le_mul_of_nonneg_left (hTq n (w n)) (by linarith [hγ1 n] : 0 ≤ 1 - γ n)
    have a2 := mul_le_mul_of_nonneg_left (hFq (w n)) (hγ0' n)
    nlinarith
  have hxq : ∀ n, ‖x (n + 3) - q‖ ≤ (1 - β n * (1 - k) * γ n) * ‖w n - q‖ + β n * γ n * s := by
    intro n
    have e : x (n + 3) - q = (1 - β n) • (T n (w n) - q) + β n • (T n (z n) - q) := by
      rw [hx n]; module
    rw [e]
    refine (norm_comb_le₂ _ _ (hb0 n) (hb1 n)).trans ?_
    have a1 := mul_le_mul_of_nonneg_left (hTq n (w n)) (by linarith [hb1 n] : 0 ≤ 1 - β n)
    have a2 := mul_le_mul_of_nonneg_left ((hTq n (z n)).trans (hzq n)) (hb0 n)
    nlinarith
  -- Step 1: boundedness of `x (n+2)`
  set B := max ‖x 2 - q‖ ((2 * M / ε₁ + s) / (1 - k)) with hB
  have hB2 : 2 * M / ε₁ + s ≤ (1 - k) * B := by
    have : (2 * M / ε₁ + s) / (1 - k) ≤ B := le_max_right _ _
    rw [div_le_iff₀ h1k] at this
    linarith
  have hbdd : ∀ n, ‖x (n + 2) - q‖ ≤ B := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      change ‖x (n + 3) - q‖ ≤ B
      have hc0 : 0 ≤ 1 - β n * (1 - k) * γ n := by linarith [ht1 n]
      have hc1 : 1 - β n * (1 - k) * γ n ≤ 1 := by linarith [ht0 n]
      have a1 := mul_le_mul_of_nonneg_left ((hwq n).trans (add_le_add ih le_rfl)) hc0
      have a2 : (1 - β n * (1 - k) * γ n) * (2 * τ n) ≤ 2 * τ n :=
        mul_le_of_le_one_left (by linarith [hτ0 n]) hc1
      have a3 := hτM n
      have a4 : 2 * M ≤ β n * (2 * M / ε₁) := by
        rw [mul_div_assoc', le_div_iff₀ hε₁]
        nlinarith [mul_le_mul_of_nonneg_left (hβlo n) (by linarith : (0 : ℝ) ≤ 2 * M)]
      have a5 := mul_le_mul_of_nonneg_left a4 (hγ0' n)
      have a6 := mul_le_mul_of_nonneg_left hB2 (mul_nonneg (hb0 n) (hγ0' n))
      linear_combination hxq n + a1 + a2 + 2 * a3 + a5 + a6
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbdd 0)
  have hwB : ∀ n, ‖w n - q‖ ≤ B + 2 * M := fun n => by linarith [hwq n, hbdd n, hτle n]
  have hzB : ∀ n, ‖z n - q‖ ≤ B + 2 * M + s := by
    intro n
    have hc1 : 1 - (1 - k) * γ n ≤ 1 := by nlinarith [hγ0 n]
    have hc0 : 0 ≤ 1 - (1 - k) * γ n := by nlinarith [hγ0 n, hγ1 n]
    have h1 := mul_le_mul_of_nonneg_left (hwB n) hc0
    have h2 : (1 - (1 - k) * γ n) * (B + 2 * M) ≤ B + 2 * M :=
      mul_le_of_le_one_left (by positivity) hc1
    have h3 : γ n * s ≤ s := mul_le_of_le_one_left hs0 (hγ1' n)
    linarith [hzq n]
  -- Step 2: the key one-step inequality
  set K := 4 * B + 4 * M with hK
  have hK0 : 0 ≤ K := by positivity
  have hkey : ∀ n, ‖x (n + 3) - q‖ ^ 2 ≤ (1 - β n * (1 - k) * γ n) * ‖x (n + 2) - q‖ ^ 2 +
      τ n * K + 2 * (β n * γ n * ⟪F q - q, z n - q⟫) -
        β n * (1 - β n) * ‖T n (w n) - T n (z n)‖ ^ 2 := by
    intro n
    have hc0 : 0 ≤ 1 - (1 - k) * γ n := by nlinarith [hγ0 n, hγ1 n]
    have hc1 : 1 - (1 - k) * γ n ≤ 1 := by nlinarith [hγ0 n]
    have i1 := norm_sq_convex_comb (T n (w n) - q) (T n (z n) - q) (β n)
    rw [show (1 - β n) • (T n (w n) - q) + β n • (T n (z n) - q) = x (n + 3) - q by
        rw [hx n]; module,
      show (T n (w n) - q) - (T n (z n) - q) = T n (w n) - T n (z n) by abel] at i1
    have i2 : ‖T n (w n) - q‖ ^ 2 ≤ ‖w n - q‖ ^ 2 := by gcongr; exact hTq _ _
    have i2' : ‖T n (z n) - q‖ ^ 2 ≤ ‖z n - q‖ ^ 2 := by gcongr; exact hTq _ _
    have i3 : ‖z n - q‖ ^ 2 ≤ (1 - (1 - k) * γ n) * ‖w n - q‖ ^ 2 +
        2 * (γ n * ⟪F q - q, z n - q⟫) := by
      set u := (1 - γ n) • (T n (w n) - q) + γ n • (F (w n) - F q) with hu
      set v := γ n • (F q - q) with hv
      have e : z n - q = u + v := by rw [hz n, hu, hv]; module
      have hu_le : ‖u‖ ≤ (1 - (1 - k) * γ n) * ‖w n - q‖ := by
        refine (norm_comb_le₂ _ _ (hγ0' n) (hγ1' n)).trans ?_
        have a1 := mul_le_mul_of_nonneg_left (hTq n (w n)) (by linarith [hγ1 n] : 0 ≤ 1 - γ n)
        have a2 := mul_le_mul_of_nonneg_left (hF (w n) q) (hγ0' n)
        nlinarith
      have hu_sq : ‖u‖ ^ 2 ≤ (1 - (1 - k) * γ n) * ‖w n - q‖ ^ 2 := by
        have h1 : ‖u‖ ^ 2 ≤ ((1 - (1 - k) * γ n) * ‖w n - q‖) ^ 2 := by gcongr
        have h2 : ((1 - (1 - k) * γ n) * ‖w n - q‖) ^ 2 ≤
            (1 - (1 - k) * γ n) * ‖w n - q‖ ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        exact h1.trans h2
      have hsq : ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ⟪v, u + v⟫ := by
        rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]
        nlinarith [sq_nonneg ‖v‖]
      have hinner : ⟪v, u + v⟫ = γ n * ⟪F q - q, z n - q⟫ := by
        rw [← e, hv, real_inner_smul_left]
      rw [hinner, ← e] at hsq
      linarith
    have i4 : ‖w n - q‖ ^ 2 ≤ ‖x (n + 2) - q‖ ^ 2 + τ n * K := by
      have h1 : ‖w n - q‖ ^ 2 ≤ (‖x (n + 2) - q‖ + 2 * τ n) ^ 2 := by gcongr; exact hwq n
      have hd := hbdd n
      have hd0 := norm_nonneg (x (n + 2) - q)
      have ht := hτle n
      have ht0 := hτ0 n
      have h2 : τ n * (4 * ‖x (n + 2) - q‖ + 4 * τ n) ≤ τ n * K :=
        mul_le_mul_of_nonneg_left (by rw [hK]; linarith) ht0
      linear_combination h1 + h2
    have hbz := mul_le_mul_of_nonneg_left i3 (hb0 n)
    have hbw := mul_le_mul_of_nonneg_left i2 (by linarith [hb1 n] : 0 ≤ 1 - β n)
    have hbz' := mul_le_mul_of_nonneg_left i2' (hb0 n)
    have hcoef0 : 0 ≤ 1 - β n * (1 - k) * γ n := by linarith [ht1 n]
    have hcoef1 : 1 - β n * (1 - k) * γ n ≤ 1 := by linarith [ht0 n]
    have h5 := mul_le_mul_of_nonneg_left i4 hcoef0
    have h6 : (1 - β n * (1 - k) * γ n) * (τ n * K) ≤ τ n * K :=
      mul_le_of_le_one_left (mul_nonneg (hτ0 n) hK0) hcoef1
    linear_combination i1 + hbw + hbz' + hbz + h5 + h6
  -- Step 3: Saejung–Yotkaew with `c n = ‖x (n+2) - q‖²`, `t n = β n (1 - k) γ n`
  have htpos : ∀ n, 0 < β n * (1 - k) * γ n := fun n =>
    mul_pos (mul_pos (hε₁.trans_le (hβlo n)) h1k) (hγ0 n)
  have hts : ¬ Summable fun n => β n * (1 - k) * γ n := by
    intro hsum
    refine hγs (Summable.of_nonneg_of_le hγ0' (fun n => ?_) (hsum.mul_left (1 / (ε₁ * (1 - k)))))
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hε₁ h1k)]
    nlinarith [mul_le_mul_of_nonneg_right (hβlo n) (mul_nonneg h1k.le (hγ0' n))]
  set b : ℕ → ℝ := fun n => (τ n * K + 2 * (β n * γ n * ⟪F q - q, z n - q⟫)) /
    (β n * (1 - k) * γ n) with hb_def
  have hrec : ∀ n, ‖x (n + 1 + 2) - q‖ ^ 2 ≤
      (1 - β n * (1 - k) * γ n) * ‖x (n + 2) - q‖ ^ 2 + β n * (1 - k) * γ n * b n := by
    intro n
    have hR : 0 ≤ β n * (1 - β n) * ‖T n (w n) - T n (z n)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hb0 n) (by linarith [hb1 n])) (sq_nonneg _)
    have hdiv : β n * (1 - k) * γ n * b n =
        τ n * K + 2 * (β n * γ n * ⟪F q - q, z n - q⟫) := by
      have hβ : β n ≠ 0 := (hε₁.trans_le (hβlo n)).ne'
      simp only [hb_def]; field_simp [(hγ0 n).ne', hβ, h1k.ne']
    rw [hdiv]
    change ‖x (n + 3) - q‖ ^ 2 ≤ _
    linarith [hkey n]
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    have := hC1.mul hγlim
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    field_simp [(hγ0 n).ne']
  have hc : Tendsto (fun n => ‖x (n + 2) - q‖ ^ 2) atTop (𝓝 0) := by
    refine saejung_yotkaew (t := fun n => β n * (1 - k) * γ n) (b := b) (fun n => sq_nonneg _)
      ht0 ht1 hts hrec ?_
    intro φ hφ hlim ε hε
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    -- (a) `‖T (φ i) (w (φ i)) - T (φ i) (z (φ i))‖ → 0`
    set m := ε₁ * (1 - ε₂) with hm
    have hm0 : 0 < m := mul_pos hε₁ (by linarith)
    set Z := B + 2 * M + s with hZdef
    set Q := M * K + 2 * (s * Z) with hQ
    have hRbound : ∀ n, m * ‖T n (w n) - T n (z n)‖ ^ 2 ≤
        (‖x (n + 2) - q‖ ^ 2 - ‖x (n + 3) - q‖ ^ 2) + γ n * Q := by
      intro n
      have h := hkey n
      have hbm : m ≤ β n * (1 - β n) :=
        mul_le_mul (hβlo n) (by linarith [hβhi n]) (by linarith [hε₂]) (hb0 n)
      have h1 : m * ‖T n (w n) - T n (z n)‖ ^ 2 ≤ β n * (1 - β n) * ‖T n (w n) - T n (z n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbm (sq_nonneg _)
      have hI : |⟪F q - q, z n - q⟫| ≤ s * Z :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hzB n) hs0)
      have h2 : β n * ⟪F q - q, z n - q⟫ ≤ s * Z :=
        ((mul_le_mul_of_nonneg_left (le_abs_self _) (hb0 n)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (hb1 n))).trans hI
      have h3 : β n * γ n * ⟪F q - q, z n - q⟫ ≤ γ n * (s * Z) := by
        have := mul_le_mul_of_nonneg_left h2 (hγ0' n)
        linarith
      have h4 : τ n * K ≤ γ n * (M * K) := by
        have := mul_le_mul_of_nonneg_right (hτM n) hK0
        linarith
      have h5 : 0 ≤ β n * (1 - k) * γ n * ‖x (n + 2) - q‖ ^ 2 :=
        mul_nonneg (ht0 n) (sq_nonneg _)
      nlinarith
    have hRlim : Tendsto (fun i => ‖T (φ i) (w (φ i)) - T (φ i) (z (φ i))‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun i => hu.trans_le
        (sq_nonneg _), fun u hu => ?_⟩
      have hδ' : 0 < m * u / 3 := by positivity
      have hγQ : Tendsto (fun i => γ (φ i) * Q) atTop (𝓝 0) := by
        simpa using (hγlim.comp hφt).mul_const Q
      filter_upwards [hlim _ hδ', (tendsto_order.1 hγQ).2 _ hδ'] with i h1 h2
      have h3 := hRbound (φ i)
      have h4 : m * ‖T (φ i) (w (φ i)) - T (φ i) (z (φ i))‖ ^ 2 < m * u := by
        have : ‖x (φ i + 3) - q‖ ^ 2 = ‖x (φ i + 1 + 2) - q‖ ^ 2 := rfl
        linarith
      exact lt_of_mul_lt_mul_left h4 hm0.le
    have hTwz : Tendsto (fun i => T (φ i) (w (φ i)) - T (φ i) (z (φ i))) atTop (𝓝 0) :=
      tendsto_zero_of_norm_sq hRlim
    -- `z n - T n (w n) = γ n • (F (w n) - T n (w n))` is small
    set M2 := (k + 1) * (B + 2 * M) + s with hM2
    have hzTw : Tendsto (fun i => z (φ i) - T (φ i) (w (φ i))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => γ (φ i) * M2) (fun i => ?_)
        (by simpa using (hγlim.comp hφt).mul_const M2)
      have e : z (φ i) - T (φ i) (w (φ i)) = γ (φ i) • (F (w (φ i)) - T (φ i) (w (φ i))) := by
        rw [hz (φ i)]; module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ0' _)]
      refine mul_le_mul_of_nonneg_left ?_ (hγ0' _)
      calc ‖F (w (φ i)) - T (φ i) (w (φ i))‖ = ‖(F (w (φ i)) - q) - (T (φ i) (w (φ i)) - q)‖ := by
            congr 1; abel
        _ ≤ ‖F (w (φ i)) - q‖ + ‖T (φ i) (w (φ i)) - q‖ := norm_sub_le _ _
        _ ≤ (k * ‖w (φ i) - q‖ + s) + ‖w (φ i) - q‖ := add_le_add (hFq _) (hTq _ _)
        _ ≤ M2 := by nlinarith [hwB (φ i), norm_nonneg (w (φ i) - q)]
    have hzT : Tendsto (fun i => z (φ i) - T (φ i) (z (φ i))) atTop (𝓝 0) := by
      have := hzTw.add hTwz
      simp only [add_zero] at this
      refine this.congr fun i => ?_
      abel
    -- (b) `limsup ⟪F q - q, z (φ i) - q⟫ ≤ 0`
    have hlimsup : ∀ ε' > 0, ∀ᶠ i in atTop, ⟪F q - q, z (φ i) - q⟫ ≤ ε' := by
      intro ε' hε'
      by_contra hcon
      rw [not_eventually] at hcon
      set Y := Metric.closedBall q Z ∩ {v | ε' ≤ ⟪F q - q, v - q⟫} with hY
      have hfr : ∃ᶠ i in atTop, z (φ i) ∈ Y := hcon.mono fun i hi =>
        ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzB _, (not_le.1 hi).le⟩
      have hYcl : IsClosed Y := Metric.isClosed_closedBall.inter
        (isClosed_le continuous_const
          (continuous_const.inner (continuous_id.sub continuous_const)))
      obtain ⟨p, hpY, ψ, hψ, hp⟩ := tendsto_subseq_of_frequently_bounded
        (Metric.isBounded_closedBall.subset Set.inter_subset_left) hfr
      rw [hYcl.closure_eq] at hpY
      -- extend `z ∘ φ` to a full sequence `v`, equal to `q ∈ Γ` off the range of `φ`
      set v : ℕ → E := Function.extend φ (fun i => z (φ i)) (fun _ => q) with hv
      have hvφ : ∀ i, v (φ i) = z (φ i) := fun i => hφ.injective.extend_apply _ _ i
      have hvq : ∀ n, (¬ ∃ i, φ i = n) → v n = q := fun n hn =>
        Function.extend_apply' _ _ n hn
      have hZ0 : 0 ≤ Z := by positivity
      have hvb : ∃ C, ∀ n, ‖v n‖ ≤ C := ⟨‖q‖ + Z, fun n => by
        by_cases hn : ∃ i, φ i = n
        · obtain ⟨i, rfl⟩ := hn
          rw [hvφ]
          have h1 := norm_sub_norm_le (z (φ i)) q
          linarith [hzB (φ i)]
        · rw [hvq n hn]; linarith⟩
      have hvT : Tendsto (fun n => v n - T n (v n)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨I, hI⟩ := Metric.tendsto_atTop.1 hzT ε hε
        refine ⟨φ I, fun n hn => ?_⟩
        by_cases h : ∃ i, φ i = n
        · obtain ⟨i, rfl⟩ := h
          have hi : I ≤ i := hφ.le_iff_le.1 hn
          rw [hvφ]
          exact hI i hi
        · rw [hvq n h, hq n, sub_self, dist_self]
          exact hε
      have hclus : MapClusterPt p atTop v := by
        rw [mapClusterPt_iff_frequently]
        intro t ht
        rw [frequently_atTop]
        intro N
        obtain ⟨J, hJ⟩ := eventually_atTop.1 (hp ht)
        refine ⟨φ (ψ (max J N)), ?_, ?_⟩
        · exact (le_max_right J N).trans ((hψ.id_le _).trans (hφ.id_le _))
        · rw [hvφ]
          exact hJ _ (le_max_left _ _)
      have hTp : ∀ m, T m p = p := hZ v hvb hvT p hclus
      have h1 : ε' ≤ ⟪F q - q, p - q⟫ := hpY.2
      have h2 := hqvi p hTp
      linarith
    -- (c) conclude `limsup b (φ i) ≤ 0`
    have hbform : ∀ n, b n = τ n / γ n * K / (β n * (1 - k)) +
        2 * ⟪F q - q, z n - q⟫ / (1 - k) := by
      intro n
      have hβ : 0 < β n := hε₁.trans_le (hβlo n)
      simp only [hb_def]
      field_simp [(hγ0 n).ne', hβ.ne', h1k.ne']
    have hε4 : 0 < ε * (1 - k) / 4 := by positivity
    have hcoef : 0 < ε * (ε₁ * (1 - k)) / (2 * (K + 1)) := by positivity
    have hC1φ := hC1.comp hφt
    filter_upwards [hlimsup _ hε4, (tendsto_order.1 hC1φ).2 _ hcoef] with i h1 h2
    have hβ : 0 < β (φ i) := hε₁.trans_le (hβlo (φ i))
    have hr0 : 0 ≤ τ (φ i) / γ (φ i) := div_nonneg (hτ0 _) (hγ0' _)
    have h2' : τ (φ i) / γ (φ i) < ε * (ε₁ * (1 - k)) / (2 * (K + 1)) := h2
    have hA : τ (φ i) / γ (φ i) * K / (β (φ i) * (1 - k)) ≤ ε / 2 := by
      rw [div_le_iff₀ (mul_pos hβ h1k)]
      have hK1 : τ (φ i) / γ (φ i) * K ≤ τ (φ i) / γ (φ i) * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0
      have hK2 : τ (φ i) / γ (φ i) * (K + 1) ≤ ε * (ε₁ * (1 - k)) / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).1 h2'
        linear_combination (1 / 2 : ℝ) * this
      have hK3 : ε * (ε₁ * (1 - k)) / 2 ≤ ε / 2 * (β (φ i) * (1 - k)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hβlo (φ i)) h1k.le)
          (by positivity : (0 : ℝ) ≤ ε / 2)
        linarith
      linarith
    have hB' : 2 * ⟪F q - q, z (φ i) - q⟫ / (1 - k) ≤ ε / 2 := by
      rw [div_le_iff₀ h1k]; linarith
    rw [hbform]
    linarith
  have hx2 : Tendsto (fun n => x (n + 2)) atTop (𝓝 q) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_norm_sq hc)
  exact (tendsto_add_atTop_iff_nat 2).1 hx2

/-- **Theorem 1 of Wattanataweekul–Janngam–Suantai (2023) for a family, with the paper's
`ϑₙ, δₙ`** (13)–(14), indices as in `mtiva_converges_paper`. -/
theorem mtiva_family_converges_paper {T : ℕ → E → E} {F : E → E}
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, ∀ n, T n p = p) (hZ : ZCondition T) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hF : ∀ x y, ‖F x - F y‖ ≤ k * ‖x - y‖)
    {x w z : ℕ → E} {ϑ δ β γ τ μ ρ : ℕ → ℝ} {ε₁ ε₂ : ℝ}
    (hμ0 : ∀ n, 0 < μ n) (_hμb : BddAbove (Set.range μ))
    (hρ0 : ∀ n, 0 < ρ n) (_hρb : BddAbove (Set.range ρ))
    (hτ0 : ∀ n, 0 ≤ τ n) (hC1 : Tendsto (fun n => τ n / γ n) atTop (𝓝 0))
    (hε₁ : 0 < ε₁) (hβlo : ∀ n, ε₁ ≤ β n) (hβhi : ∀ n, β n ≤ ε₂) (hε₂ : ε₂ < 1)
    (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1) (hγlim : Tendsto γ atTop (𝓝 0))
    (hγs : ¬ Summable γ)
    (hϑdef : ∀ n, ϑ n = if ‖x (n + 2) - x (n + 1)‖ = 0 then μ n
      else min (μ n) (τ n / ‖x (n + 2) - x (n + 1)‖))
    (hδdef : ∀ n, δ n = if ‖x (n + 1) - x n‖ = 0 then -ρ n
      else max (-ρ n) (-τ n / ‖x (n + 1) - x n‖))
    (hw : ∀ n, w n = x (n + 2) + ϑ n • (x (n + 2) - x (n + 1)) + δ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - γ n) • T n (w n) + γ n • F (w n))
    (hx : ∀ n, x (n + 3) = (1 - β n) • T n (w n) + β n • T n (z n)) :
    ∃ q, (∀ n, T n q = q) ∧ (∀ p, (∀ n, T n p = p) → ⟪F q - q, p - q⟫ ≤ 0) ∧
      Tendsto x atTop (𝓝 q) := by
  have hϑ : ∀ n, |ϑ n| * ‖x (n + 2) - x (n + 1)‖ ≤ τ n := fun n => by
    have h := theta_spec (hμ0 n).le (hτ0 n) (norm_nonneg (x (n + 2) - x (n + 1)))
    rw [hϑdef n, abs_of_nonneg h.1]
    exact h.2
  have hδ : ∀ n, |δ n| * ‖x (n + 1) - x n‖ ≤ τ n := fun n => by
    have h := theta_spec (hρ0 n).le (hτ0 n) (norm_nonneg (x (n + 1) - x n))
    have e : δ n = -(if ‖x (n + 1) - x n‖ = 0 then ρ n
        else min (ρ n) (τ n / ‖x (n + 1) - x n‖)) := by
      rw [hδdef n]
      split_ifs
      · rfl
      · rw [neg_div, max_neg_neg]
    rw [e, abs_neg, abs_of_nonneg h.1]
    exact h.2
  exact mtiva_family_converges hT hFix hZ hk0 hk1 hF hτ0 hC1 hε₁ hβlo hβhi hε₂ hγ0 hγ1 hγlim
    hγs hϑ hδ hw hz hx

/-- **Sanity check:** the constant case `Tₙ ≡ T` of `mtiva_family_converges`, via
`zCondition_const`, gives exactly the statement of `mtiva_converges`. -/
theorem mtiva_converges' {T F : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hF : ∀ x y, ‖F x - F y‖ ≤ k * ‖x - y‖)
    {x w z : ℕ → E} {ϑ δ β γ τ : ℕ → ℝ} {ε₁ ε₂ : ℝ}
    (hτ0 : ∀ n, 0 ≤ τ n) (hC1 : Tendsto (fun n => τ n / γ n) atTop (𝓝 0))
    (hε₁ : 0 < ε₁) (hβlo : ∀ n, ε₁ ≤ β n) (hβhi : ∀ n, β n ≤ ε₂) (hε₂ : ε₂ < 1)
    (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1) (hγlim : Tendsto γ atTop (𝓝 0))
    (hγs : ¬ Summable γ)
    (hϑ : ∀ n, |ϑ n| * ‖x (n + 2) - x (n + 1)‖ ≤ τ n)
    (hδ : ∀ n, |δ n| * ‖x (n + 1) - x n‖ ≤ τ n)
    (hw : ∀ n, w n = x (n + 2) + ϑ n • (x (n + 2) - x (n + 1)) + δ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - γ n) • T (w n) + γ n • F (w n))
    (hx : ∀ n, x (n + 3) = (1 - β n) • T (w n) + β n • T (z n)) :
    ∃ q, T q = q ∧ (∀ p, T p = p → ⟪F q - q, p - q⟫ ≤ 0) ∧ Tendsto x atTop (𝓝 q) := by
  obtain ⟨p₀, hp₀⟩ := hFix
  obtain ⟨q, hq, hvi, hlim⟩ := mtiva_family_converges (T := fun _ => T) (fun _ => hT)
    ⟨p₀, fun _ => hp₀⟩ (zCondition_const hT) hk0 hk1 hF hτ0 hC1 hε₁ hβlo hβhi hε₂ hγ0 hγ1
    hγlim hγs hϑ hδ hw hz hx
  exact ⟨q, hq 0, fun p hp => hvi p fun _ => hp, hlim⟩

end FixLean
