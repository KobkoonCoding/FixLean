import FixLean.Viscosity
import FixLean.SaejungYotkaew

/-!
# Strong convergence of IVMSPA (Janngam et al. 2023, Theorem 1), finite dimension

Source: K. Janngam, S. Suantai, Y. J. Cho, A. Kaewkhao, R. Wattanataweekul, *A Novel Inertial
Viscosity Algorithm for Bilevel Optimization Problems Applied to Classification Problems*,
Mathematics 11(14) (2023) 3241, https://doi.org/10.3390/math11143241, Theorem 1 and
Algorithm 1 (IVMSPA).

Algorithm 1 with `Tₙ ≡ T` reads, for `n ≥ 1`,
`yₙ = xₙ + θₙ(xₙ − xₙ₋₁)`, `zₙ = (1 − αₙ)yₙ + αₙ S yₙ`, `wₙ = (1 − βₙ)zₙ + βₙ T zₙ`,
`xₙ₊₁ = (1 − γₙ)wₙ + γₙ T wₙ`. Here sequences start at `0`, so `y n, z n, w n` use `x (n+1)` and
`x n`, and produce `x (n+2)`.

Differences from the paper, all of them special cases or mild generalisations:
* finite-dimensional real inner product space `E` and `C = E`;
* `Tₙ ≡ T` nonexpansive with `Fix T ≠ ∅` (then condition (Z) holds, Remark 1 of the paper).
  This is a substantial specialisation: the paper's theorem covers a family `{Tₙ}` satisfying
  condition (Z), which is what its Theorem 2 needs for varying step sizes `cₙ`. The family case,
  and hence Theorem 2 with varying `cₙ`, is not covered here;
* `θₙ` is any sequence with `0 ≤ θₙ` and `θₙ ‖xₙ − xₙ₋₁‖ ≤ αₙ τₙ`; the paper's choice
  `θₙ = min{(pₙ − 1)/pₙ₊₁, αₙτₙ/‖xₙ − xₙ₋₁‖}` satisfies this (`theta_spec` below), and this is
  the only property of `θₙ` used in the proof (`ivmspa_converges_paper` uses the paper's `θₙ`);
* `S` is a `k`-contraction with `0 ≤ k < 1` (the paper has `0 < k < 1`).
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

/-- The inertial parameter of Algorithm 1 satisfies `0 ≤ θₙ` and `θₙ ‖xₙ − xₙ₋₁‖ ≤ αₙ τₙ`:
if `θ = P` when `d = 0` and `θ = min P (α τ / d)` otherwise, with `P ≥ 0`, `α τ ≥ 0`, `d ≥ 0`,
then `0 ≤ θ` and `θ * d ≤ α τ`. (In the paper `P = (pₙ − 1)/pₙ₊₁` and `d = ‖xₙ − xₙ₋₁‖`.) -/
lemma theta_spec {P ατ d : ℝ} (hP : 0 ≤ P) (hατ : 0 ≤ ατ) (hd : 0 ≤ d) :
    let θ := if d = 0 then P else min P (ατ / d)
    0 ≤ θ ∧ θ * d ≤ ατ := by
  intro θ
  by_cases h : d = 0
  · simp only [θ, h, ite_true, mul_zero]; exact ⟨hP, hατ⟩
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    simp only [θ, h, ite_false]
    refine ⟨le_min hP (div_nonneg hατ hd), ?_⟩
    calc min P (ατ / d) * d ≤ ατ / d * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd
      _ = ατ := div_mul_cancel₀ _ hpos.ne'

/-- The sequence `p₁ = 1`, `pₙ₊₁ = (1 + √(1 + 4 pₙ²)) / 2` of Algorithm 1 satisfies `pₙ ≥ 1`,
so `(pₙ - 1) / pₙ₊₁ ≥ 0` and `theta_spec` applies to the paper's `θₙ`. (Indexed from `0` here.) -/
lemma fista_seq_ge_one {p : ℕ → ℝ} (h0 : p 0 = 1)
    (hp : ∀ n, p (n + 1) = (1 + √(1 + 4 * p n ^ 2)) / 2) (n : ℕ) :
    1 ≤ p n ∧ 0 ≤ (p n - 1) / p (n + 1) := by
  have hge : ∀ n, 1 ≤ p n := by
    intro n
    induction n with
    | zero => rw [h0]
    | succ n _ =>
      rw [hp n]
      have : 1 ≤ √(1 + 4 * p n ^ 2) :=
        (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg (p n)])
      linarith
  exact ⟨hge n, div_nonneg (by linarith [hge n]) (by linarith [hge (n + 1)])⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖(1 - a) • u + a • v‖ ≤ (1 - a) ‖u‖ + a ‖v‖` for `a ∈ [0, 1]`. -/
private lemma norm_comb_le' (u v : E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖(1 - a) • u + a • v‖ ≤ (1 - a) * ‖u‖ + a * ‖v‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
    abs_of_nonneg (by linarith : 0 ≤ 1 - a)]

variable [FiniteDimensional ℝ E]

/-- **Theorem 1 of Janngam et al. (2023), finite-dimensional case with `Tₙ ≡ T`.**
Let `E` be a finite-dimensional real inner product space, `T : E → E` nonexpansive with
`Fix T ≠ ∅`, and `S : E → E` a `k`-contraction (`0 ≤ k < 1`). Let
`y n = x (n+1) + θ n • (x (n+1) - x n)`, `z n = (1 - α n) • y n + α n • S (y n)`,
`w n = (1 - β n) • z n + β n • T (z n)`, `x (n+2) = (1 - γ n) • w n + γ n • T (w n)`, with
* (C1) `0 < a₁ ≤ β n ≤ a₂ < 1`;
* (C2) `0 < α n < 1`, `0 < γ n < 1`, `α n → 0`, `∑ α n = ∞` (`¬ Summable α`);
* (C3) `τ n > 0`, `τ n → 0`;
* `0 ≤ θ n` and `θ n ‖x (n+1) - x n‖ ≤ α n τ n` (satisfied by the paper's `θₙ`, `theta_spec`).

Then `x n` converges to `q ∈ Fix T` with `⟪S q - q, p - q⟫ ≤ 0` for all `p ∈ Fix T`,
i.e. `q = P_{Fix T} (S q)`. -/
theorem ivmspa_converges {T S : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hS : ∀ x y, ‖S x - S y‖ ≤ k * ‖x - y‖)
    {x y z w : ℕ → E} {θ α β γ τ : ℕ → ℝ} {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (hβlo : ∀ n, a₁ ≤ β n) (hβhi : ∀ n, β n ≤ a₂) (ha₂ : a₂ < 1)
    (hα0 : ∀ n, 0 < α n) (hα1 : ∀ n, α n < 1) (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1)
    (hαlim : Tendsto α atTop (𝓝 0)) (hαs : ¬ Summable α)
    (hτ0 : ∀ n, 0 < τ n) (hτlim : Tendsto τ atTop (𝓝 0))
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ : ∀ n, θ n * ‖x (n + 1) - x n‖ ≤ α n * τ n)
    (hy : ∀ n, y n = x (n + 1) + θ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - α n) • y n + α n • S (y n))
    (hw : ∀ n, w n = (1 - β n) • z n + β n • T (z n))
    (hx : ∀ n, x (n + 2) = (1 - γ n) • w n + γ n • T (w n)) :
    ∃ q, T q = q ∧ (∀ p, T p = p → ⟪S q - q, p - q⟫ ≤ 0) ∧ Tendsto x atTop (𝓝 q) := by
  have hTc := continuous_of_nonexpansive hT
  obtain ⟨q, hqF, hqvi⟩ := exists_viscosity_point (K := {p | T p = p}) hFix
    (isClosed_fixedPoints hTc) (convex_fixedPoints hT) hk0 hk1 hS
  have hq : T q = q := hqF
  refine ⟨q, hq, hqvi, ?_⟩
  have h1k : 0 < 1 - k := by linarith
  have hα0' : ∀ n, 0 ≤ α n := fun n => (hα0 n).le
  have hα1' : ∀ n, α n ≤ 1 := fun n => (hα1 n).le
  have ht1 : ∀ n, (1 - k) * α n ≤ 1 := fun n => by nlinarith [hα0 n, hα1 n]
  have hSq : ∀ v, ‖S v - q‖ ≤ k * ‖v - q‖ + ‖S q - q‖ := fun v =>
    calc ‖S v - q‖ = ‖(S v - S q) + (S q - q)‖ := by congr 1; abel
      _ ≤ ‖S v - S q‖ + ‖S q - q‖ := norm_add_le _ _
      _ ≤ k * ‖v - q‖ + ‖S q - q‖ := by gcongr; exact hS _ _
  have hTq : ∀ v, ‖T v - q‖ ≤ ‖v - q‖ := fun v => by simpa [hq] using hT v q
  obtain ⟨τb, hτb⟩ := hτlim.bddAbove_range
  have hτle : ∀ n, τ n ≤ τb := fun n => hτb ⟨n, rfl⟩
  have hτb0 : 0 ≤ τb := (hτ0 0).le.trans (hτle 0)
  have hατ : ∀ n, α n * τ n ≤ τb := fun n => by nlinarith [hα0 n, hα1 n, hτ0 n, hτle n]
  set s := ‖S q - q‖ with hs
  -- norm estimates along one iteration
  have hyq : ∀ n, ‖y n - q‖ ≤ ‖x (n + 1) - q‖ + α n * τ n := by
    intro n
    have e : y n - q = (x (n + 1) - q) + θ n • (x (n + 1) - x n) := by rw [hy n]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 n)]
    exact hθ n
  have hzq : ∀ n, ‖z n - q‖ ≤ (1 - (1 - k) * α n) * ‖y n - q‖ + α n * s := by
    intro n
    have e : z n - q = (1 - α n) • (y n - q) + α n • (S (y n) - q) := by rw [hz n]; module
    rw [e]
    refine (norm_comb_le' _ _ (hα0' n) (hα1' n)).trans ?_
    have := mul_le_mul_of_nonneg_left (hSq (y n)) (hα0' n)
    nlinarith
  have hwq : ∀ n, ‖w n - q‖ ≤ ‖z n - q‖ := by
    intro n
    have e : w n - q = (1 - β n) • (z n - q) + β n • (T (z n) - q) := by rw [hw n]; module
    have hb0 : 0 ≤ β n := ha₁.le.trans (hβlo n)
    have hb1 : β n ≤ 1 := (hβhi n).trans ha₂.le
    rw [e]
    refine (norm_comb_le' _ _ hb0 hb1).trans ?_
    nlinarith [hTq (z n), mul_le_mul_of_nonneg_left (hTq (z n)) hb0]
  have hxq : ∀ n, ‖x (n + 2) - q‖ ≤ ‖w n - q‖ := by
    intro n
    have e : x (n + 2) - q = (1 - γ n) • (w n - q) + γ n • (T (w n) - q) := by rw [hx n]; module
    rw [e]
    refine (norm_comb_le' _ _ (hγ0 n).le (hγ1 n).le).trans ?_
    nlinarith [hTq (w n), mul_le_mul_of_nonneg_left (hTq (w n)) (hγ0 n).le]
  -- Step 1: boundedness of `x (n+1)`
  set B := max ‖x 1 - q‖ ((τb + s) / (1 - k)) with hB
  have hB2 : τb + s ≤ (1 - k) * B := by
    have : (τb + s) / (1 - k) ≤ B := le_max_right _ _
    rw [div_le_iff₀ h1k] at this
    linarith
  have hbdd : ∀ n, ‖x (n + 1) - q‖ ≤ B := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      change ‖x (n + 2) - q‖ ≤ B
      have hc0 : 0 ≤ 1 - (1 - k) * α n := by linarith [ht1 n]
      have h1 := hxq n
      have h2 := hwq n
      have h3 := hzq n
      have h4 := mul_le_mul_of_nonneg_left ((hyq n).trans (add_le_add ih le_rfl)) hc0
      have h5 : (1 - (1 - k) * α n) * (α n * τ n) ≤ α n * τb := by
        have : α n * τ n ≤ α n * τb := mul_le_mul_of_nonneg_left (hτle n) (hα0' n)
        nlinarith [mul_nonneg (hα0' n) (hτ0 n).le, mul_nonneg h1k.le (hα0' n)]
      have h6 := mul_le_mul_of_nonneg_left hB2 (hα0' n)
      nlinarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbdd 0)
  have hyB : ∀ n, ‖y n - q‖ ≤ B + τb := fun n => (hyq n).trans (add_le_add (hbdd n) (hατ n))
  have hzB : ∀ n, ‖z n - q‖ ≤ B + τb + s := by
    intro n
    have hc0 : 0 ≤ 1 - (1 - k) * α n := by linarith [ht1 n]
    have hc1 : 1 - (1 - k) * α n ≤ 1 := by nlinarith [hα0 n]
    have h1 := mul_le_mul_of_nonneg_left (hyB n) hc0
    have h2 : α n * s ≤ s := mul_le_of_le_one_left (norm_nonneg _) (hα1' n)
    have h3 : (1 - (1 - k) * α n) * (B + τb) ≤ B + τb :=
      mul_le_of_le_one_left (by positivity) hc1
    linarith [hzq n]
  -- Step 2: the key one-step inequality (cf. (16) in the paper)
  set K := 2 * B + τb with hK
  have hkey : ∀ n, ‖x (n + 2) - q‖ ^ 2 ≤ (1 - (1 - k) * α n) * ‖x (n + 1) - q‖ ^ 2 +
      α n * τ n * K + 2 * (α n * ⟪S q - q, z n - q⟫) -
        β n * (1 - β n) * ‖z n - T (z n)‖ ^ 2 := by
    intro n
    have hc0 : 0 ≤ 1 - (1 - k) * α n := by linarith [ht1 n]
    have hc1 : 1 - (1 - k) * α n ≤ 1 := by nlinarith [hα0 n]
    -- `x (n+2)` and `w n`
    have i1 : ‖x (n + 2) - q‖ ^ 2 ≤ ‖w n - q‖ ^ 2 := by gcongr; exact hxq n
    -- `w n` and `z n`
    have i2 : ‖w n - q‖ ^ 2 ≤ ‖z n - q‖ ^ 2 - β n * (1 - β n) * ‖z n - T (z n)‖ ^ 2 := by
      have e := norm_sq_convex_comb (z n - q) (T (z n) - q) (β n)
      rw [show (1 - β n) • (z n - q) + β n • (T (z n) - q) = w n - q by rw [hw n]; module,
        show (z n - q) - (T (z n) - q) = z n - T (z n) by abel] at e
      have hb0 : 0 ≤ β n := ha₁.le.trans (hβlo n)
      have hsq : ‖T (z n) - q‖ ^ 2 ≤ ‖z n - q‖ ^ 2 := by gcongr; exact hTq _
      have := mul_le_mul_of_nonneg_left hsq hb0
      nlinarith
    -- `z n` and `y n`
    have i3 : ‖z n - q‖ ^ 2 ≤ (1 - (1 - k) * α n) * ‖y n - q‖ ^ 2 +
        2 * (α n * ⟪S q - q, z n - q⟫) := by
      set u := (1 - α n) • (y n - q) + α n • (S (y n) - S q) with hu
      set v := α n • (S q - q) with hv
      have e : z n - q = u + v := by rw [hz n, hu, hv]; module
      have hu_le : ‖u‖ ≤ (1 - (1 - k) * α n) * ‖y n - q‖ := by
        refine (norm_comb_le' _ _ (hα0' n) (hα1' n)).trans ?_
        have := mul_le_mul_of_nonneg_left (hS (y n) q) (hα0' n)
        nlinarith
      have hu_sq : ‖u‖ ^ 2 ≤ (1 - (1 - k) * α n) * ‖y n - q‖ ^ 2 := by
        have h1 : ‖u‖ ^ 2 ≤ ((1 - (1 - k) * α n) * ‖y n - q‖) ^ 2 := by gcongr
        have h2 : ((1 - (1 - k) * α n) * ‖y n - q‖) ^ 2 ≤
            (1 - (1 - k) * α n) * ‖y n - q‖ ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        exact h1.trans h2
      have hsq : ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ⟪v, u + v⟫ := by
        rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]
        nlinarith [sq_nonneg ‖v‖]
      have hinner : ⟪v, u + v⟫ = α n * ⟪S q - q, z n - q⟫ := by
        rw [← e, hv, real_inner_smul_left]
      rw [hinner, ← e] at hsq
      linarith
    -- `y n` and `x (n+1)`
    have i4 : ‖y n - q‖ ^ 2 ≤ ‖x (n + 1) - q‖ ^ 2 + α n * τ n * K := by
      have h1 : ‖y n - q‖ ^ 2 ≤ (‖x (n + 1) - q‖ + α n * τ n) ^ 2 := by gcongr; exact hyq n
      have hατ0 : 0 ≤ α n * τ n := mul_nonneg (hα0' n) (hτ0 n).le
      have h2 : (‖x (n + 1) - q‖ + α n * τ n) ^ 2 ≤ ‖x (n + 1) - q‖ ^ 2 + α n * τ n * K := by
        have hd := hbdd n
        have h3 := hατ n
        have : α n * τ n * (2 * ‖x (n + 1) - q‖ + α n * τ n) ≤ α n * τ n * K :=
          mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hατ0
        nlinarith
      exact h1.trans h2
    have i5 : (1 - (1 - k) * α n) * ‖y n - q‖ ^ 2 ≤
        (1 - (1 - k) * α n) * ‖x (n + 1) - q‖ ^ 2 + α n * τ n * K := by
      have h1 := mul_le_mul_of_nonneg_left i4 hc0
      have hK0 : 0 ≤ α n * τ n * K :=
        mul_nonneg (mul_nonneg (hα0' n) (hτ0 n).le) (by rw [hK]; positivity)
      have h2 : (1 - (1 - k) * α n) * (α n * τ n * K) ≤ α n * τ n * K :=
        mul_le_of_le_one_left hK0 hc1
      nlinarith
    linarith
  -- Step 3: apply the Saejung–Yotkaew lemma to `c n = ‖x (n+1) - q‖²`
  set b : ℕ → ℝ := fun n => (τ n * K + 2 * ⟪S q - q, z n - q⟫) / (1 - k) with hb_def
  have hrec : ∀ n, ‖x (n + 1 + 1) - q‖ ^ 2 ≤
      (1 - (1 - k) * α n) * ‖x (n + 1) - q‖ ^ 2 + (1 - k) * α n * b n := by
    intro n
    have h := hkey n
    have hR : 0 ≤ β n * (1 - β n) * ‖z n - T (z n)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (ha₁.le.trans (hβlo n)) (by linarith [hβhi n]))
        (sq_nonneg _)
    have hdiv : (1 - k) * α n * b n = α n * τ n * K + 2 * (α n * ⟪S q - q, z n - q⟫) := by
      simp only [hb_def]; field_simp
    rw [hdiv]
    change ‖x (n + 2) - q‖ ^ 2 ≤ _
    linarith
  have hc : Tendsto (fun n => ‖x (n + 1) - q‖ ^ 2) atTop (𝓝 0) := by
    refine saejung_yotkaew (t := fun n => (1 - k) * α n) (b := b) (fun n => sq_nonneg _)
      (fun n => mul_nonneg h1k.le (hα0' n)) ht1
      (fun hs' => hαs ((summable_mul_left_iff h1k.ne').1 hs')) hrec ?_
    intro φ hφ hlim ε hε
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    -- (a) `‖z (φ i) - T (z (φ i))‖ → 0`
    set m := a₁ * (1 - a₂) with hm
    have hm0 : 0 < m := mul_pos ha₁ (by linarith)
    set Q := τb * K + 2 * (s * (B + τb + s)) with hQ
    have hRbound : ∀ n, m * ‖z n - T (z n)‖ ^ 2 ≤
        (‖x (n + 1) - q‖ ^ 2 - ‖x (n + 2) - q‖ ^ 2) + α n * Q := by
      intro n
      have h := hkey n
      have hbm : m ≤ β n * (1 - β n) :=
        mul_le_mul (hβlo n) (by linarith [hβhi n]) (by linarith [ha₂])
          (ha₁.le.trans (hβlo n))
      have h1 : m * ‖z n - T (z n)‖ ^ 2 ≤ β n * (1 - β n) * ‖z n - T (z n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbm (sq_nonneg _)
      have h2 : ⟪S q - q, z n - q⟫ ≤ s * (B + τb + s) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hzB n) (norm_nonneg _))
      have h3 : α n * τ n * K ≤ α n * (τb * K) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hτle n) (by rw [hK]; positivity)) (hα0' n)
      have h4 : α n * ⟪S q - q, z n - q⟫ ≤ α n * (s * (B + τb + s)) :=
        mul_le_mul_of_nonneg_left h2 (hα0' n)
      have h5 : 0 ≤ (1 - k) * α n * ‖x (n + 1) - q‖ ^ 2 :=
        mul_nonneg (mul_nonneg h1k.le (hα0' n)) (sq_nonneg _)
      nlinarith
    have hRlim : Tendsto (fun i => ‖z (φ i) - T (z (φ i))‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun i => hu.trans_le
        (sq_nonneg _), fun u hu => ?_⟩
      have hδ : 0 < m * u / 3 := by positivity
      have hαQ : Tendsto (fun i => α (φ i) * Q) atTop (𝓝 0) := by
        simpa using (hαlim.comp hφt).mul_const Q
      filter_upwards [hlim _ hδ, (tendsto_order.1 hαQ).2 _ hδ] with i h1 h2
      have h3 := hRbound (φ i)
      have h4 : m * ‖z (φ i) - T (z (φ i))‖ ^ 2 < m * u := by
        have : ‖x (φ i + 2) - q‖ ^ 2 = ‖x (φ i + 1 + 1) - q‖ ^ 2 := rfl
        linarith
      exact lt_of_mul_lt_mul_left h4 hm0.le
    have hzT : Tendsto (fun i => z (φ i) - T (z (φ i))) atTop (𝓝 0) :=
      tendsto_zero_of_norm_sq hRlim
    -- (b) `limsup ⟪S q - q, z (φ i) - q⟫ ≤ 0`
    have hlimsup : ∀ ε' > 0, ∀ᶠ i in atTop, ⟪S q - q, z (φ i) - q⟫ ≤ ε' := by
      intro ε' hε'
      by_contra hcon
      rw [not_eventually] at hcon
      set Z := Metric.closedBall q (B + τb + s) ∩ {v | ε' ≤ ⟪S q - q, v - q⟫} with hZ
      have hfr : ∃ᶠ i in atTop, z (φ i) ∈ Z := hcon.mono fun i hi =>
        ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzB _, (not_le.1 hi).le⟩
      have hZcl : IsClosed Z := Metric.isClosed_closedBall.inter
        (isClosed_le continuous_const
          (continuous_const.inner (continuous_id.sub continuous_const)))
      obtain ⟨p, hpZ, ψ, hψ, hp⟩ := tendsto_subseq_of_frequently_bounded
        (Metric.isBounded_closedBall.subset Set.inter_subset_left) hfr
      rw [hZcl.closure_eq] at hpZ
      have hp1 : Tendsto (fun j => z (φ (ψ j)) - T (z (φ (ψ j)))) atTop (𝓝 (p - T p)) :=
        hp.sub ((hTc.tendsto p).comp hp)
      have hp2 : Tendsto (fun j => z (φ (ψ j)) - T (z (φ (ψ j)))) atTop (𝓝 0) :=
        hzT.comp hψ.tendsto_atTop
      have hTp : T p = p := (sub_eq_zero.1 (tendsto_nhds_unique hp1 hp2)).symm
      have h1 : ε' ≤ ⟪S q - q, p - q⟫ := hpZ.2
      have h2 := hqvi p hTp
      linarith
    -- (c) conclude `limsup b (φ i) ≤ 0`
    have hε2 : 0 < ε * (1 - k) / 4 := by positivity
    have hτK : Tendsto (fun i => τ (φ i) * K) atTop (𝓝 0) := by
      simpa using (hτlim.comp hφt).mul_const K
    filter_upwards [hlimsup _ hε2, (tendsto_order.1 hτK).2 _ (by positivity : 0 < ε * (1 - k) / 2)]
      with i h1 h2
    simp only [hb_def]
    rw [div_le_iff₀ h1k]
    linarith
  have hx1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 q) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_norm_sq hc)
  exact (tendsto_add_atTop_iff_nat 1).1 hx1

/-- **Theorem 1 of Janngam et al. (2023) with the paper's inertial parameter**, finite
dimension, `Tₙ ≡ T`. Same as `ivmspa_converges`, but `θₙ` is the one of Algorithm 1:
`p₁ = 1`, `pₙ₊₁ = (1 + √(1 + 4pₙ²))/2`, and `θₙ = (pₙ − 1)/pₙ₊₁` if `xₙ = xₙ₋₁`,
`θₙ = min{(pₙ − 1)/pₙ₊₁, αₙτₙ/‖xₙ − xₙ₋₁‖}` otherwise. Indices are shifted by one: our
`p n, θ n, x (n+1), x n` are the paper's `pₙ₊₁, θₙ₊₁, xₙ₊₁, xₙ`. The case split is written
with `‖x (n+1) - x n‖ = 0`, which is equivalent to `x (n+1) = x n`. -/
theorem ivmspa_converges_paper {T S : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix : ∃ p, T p = p) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hS : ∀ x y, ‖S x - S y‖ ≤ k * ‖x - y‖)
    {x y z w : ℕ → E} {p θ α β γ τ : ℕ → ℝ} {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (hβlo : ∀ n, a₁ ≤ β n) (hβhi : ∀ n, β n ≤ a₂) (ha₂ : a₂ < 1)
    (hα0 : ∀ n, 0 < α n) (hα1 : ∀ n, α n < 1) (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1)
    (hαlim : Tendsto α atTop (𝓝 0)) (hαs : ¬ Summable α)
    (hτ0 : ∀ n, 0 < τ n) (hτlim : Tendsto τ atTop (𝓝 0))
    (hp0 : p 0 = 1) (hp : ∀ n, p (n + 1) = (1 + √(1 + 4 * p n ^ 2)) / 2)
    (hθdef : ∀ n, θ n = if ‖x (n + 1) - x n‖ = 0 then (p n - 1) / p (n + 1)
      else min ((p n - 1) / p (n + 1)) (α n * τ n / ‖x (n + 1) - x n‖))
    (hy : ∀ n, y n = x (n + 1) + θ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - α n) • y n + α n • S (y n))
    (hw : ∀ n, w n = (1 - β n) • z n + β n • T (z n))
    (hx : ∀ n, x (n + 2) = (1 - γ n) • w n + γ n • T (w n)) :
    ∃ q, T q = q ∧ (∀ p, T p = p → ⟪S q - q, p - q⟫ ≤ 0) ∧ Tendsto x atTop (𝓝 q) := by
  have hspec : ∀ n, 0 ≤ θ n ∧ θ n * ‖x (n + 1) - x n‖ ≤ α n * τ n := fun n => by
    rw [hθdef n]
    exact theta_spec (fista_seq_ge_one hp0 hp n).2
      (mul_nonneg (hα0 n).le (hτ0 n).le) (norm_nonneg _)
  exact ivmspa_converges hT hFix hk0 hk1 hS ha₁ hβlo hβhi ha₂ hα0 hα1 hγ0 hγ1 hαlim hαs
    hτ0 hτlim (fun n => (hspec n).1) (fun n => (hspec n).2) hy hz hw hx

end FixLean
