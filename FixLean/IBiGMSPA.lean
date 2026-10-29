import FixLean.IVMSPA
import FixLean.ForwardBackward

/-!
# IBiG-MSPA for bilevel optimization (Janngam et al. 2023, Theorem 2), finite dimension

Source: K. Janngam, S. Suantai, Y. J. Cho, A. Kaewkhao, R. Wattanataweekul, *A Novel Inertial
Viscosity Algorithm for Bilevel Optimization Problems Applied to Classification Problems*,
Mathematics 11(14) (2023) 3241, https://doi.org/10.3390/math11143241, Theorem 2 and
Algorithm 2 (IBiG-MSPA), with Proposition 1 (from S. Sabach, S. Shtern, SIAM J. Optim. 27
(2017) 640–660; lemma number to be checked).

The bilevel problem is `min ω(x)` subject to `x ∈ argmin (f + g)`. Algorithm 2 is Algorithm 1
with `Tₙ = prox_{cₙ g}(I − cₙ∇f)` and `S = I − s∇ω`.

Modelling choices (mathlib has no proximal operator and no subdifferential calculus):
* `∇f` is a map `G` with `‖G x − G y‖² ≤ L_f ⟪G x − G y, x − y⟫` (co-coercivity, which holds
  for convex `f` with `L_f`-Lipschitz gradient by Baillon–Haddad), `prox_{c g}` is a
  nonexpansive map `P`, and the step size is a fixed `c ∈ (0, 2/L_f]` (the paper allows a
  sequence `cₙ`);
* `Fix (P ∘ (I − c G)) = argmin (f + g)` is an explicit hypothesis (it is the standard
  optimality condition of the proximal-gradient method, not formalized here);
* `∇ω` is a map `Gω` satisfying the gradient inequality `ω x + ⟪Gω x, y − x⟫ ≤ ω y` and
  `σL/(σ+L) ‖x − y‖² + 1/(σ+L) ‖Gω x − Gω y‖² ≤ ⟪Gω x − Gω y, x − y⟫`. Both hold when `ω` is
  `σ`-strongly convex and differentiable with `L`-Lipschitz gradient (Y. Nesterov,
  *Introductory Lectures on Convex Optimization*, 2004, Theorem 2.1.12, to be checked); that
  derivation is not formalized here.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 1 (Sabach–Shtern).** Let `Gω` satisfy
`σL/(σ+L) ‖x − y‖² + 1/(σ+L) ‖Gω x − Gω y‖² ≤ ⟪Gω x − Gω y, x − y⟫` with `σ, L > 0`, and let
`0 < s ≤ 2/(L + σ)`. Then `S = I − s Gω` is a contraction with constant
`k = √(1 − 2sσL/(σ+L)) ∈ [0, 1)`. -/
theorem gradStep_contraction {Gω : E → E} {σ L s : ℝ} (hσ : 0 < σ) (hL : 0 < L) (hs : 0 < s)
    (hsL : s ≤ 2 / (L + σ))
    (hco : ∀ x y, σ * L / (σ + L) * ‖x - y‖ ^ 2 + 1 / (σ + L) * ‖Gω x - Gω y‖ ^ 2 ≤
      ⟪Gω x - Gω y, x - y⟫) :
    let k := √(1 - 2 * s * σ * L / (σ + L))
    0 ≤ k ∧ k < 1 ∧ ∀ x y, ‖(x - s • Gω x) - (y - s • Gω y)‖ ≤ k * ‖x - y‖ := by
  intro k
  have hσL : 0 < σ + L := by linarith
  set ρ := 2 * s * σ * L / (σ + L) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    have h1 : s * (σ + L) ≤ 2 := by
      have := (le_div_iff₀ (by linarith : 0 < L + σ)).1 hsL
      linarith
    rw [hρ, div_le_one hσL]
    nlinarith [sq_nonneg (σ - L), mul_pos hσ hL]
  refine ⟨Real.sqrt_nonneg _, ?_, fun x y => ?_⟩
  · rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · have hexp : (x - s • Gω x) - (y - s • Gω y) = (x - y) - s • (Gω x - Gω y) := by
      rw [smul_sub]; abel
    have hsq : ‖(x - s • Gω x) - (y - s • Gω y)‖ ^ 2 ≤ (1 - ρ) * ‖x - y‖ ^ 2 := by
      rw [hexp, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, real_inner_comm]
      have h := hco x y
      have hb : s ^ 2 ≤ 2 * s * (1 / (σ + L)) := by
        have : s ≤ 2 / (σ + L) := by rwa [add_comm] at hsL
        rw [show 2 * s * (1 / (σ + L)) = s * (2 / (σ + L)) by ring, sq]
        exact mul_le_mul_of_nonneg_left this hs.le
      have hρ' : ρ = 2 * s * (σ * L / (σ + L)) := by rw [hρ]; ring
      have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * s)
      have h3 := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Gω x - Gω y‖)
      rw [hρ']
      nlinarith
    calc ‖(x - s • Gω x) - (y - s • Gω y)‖
        = √(‖(x - s • Gω x) - (y - s • Gω y)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((1 - ρ) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = k * ‖x - y‖ := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]

variable [FiniteDimensional ℝ E]

/-- **Theorem 2 of Janngam et al. (2023), finite-dimensional case with a fixed step `c`.**
Let `E` be a finite-dimensional real inner product space and consider
`min ω(x)` subject to `x ∈ argmin (f + g)`, with the modelling assumptions of the module
docstring: `G` (for `∇f`) satisfies `‖G x − G y‖² ≤ L_f ⟪G x − G y, x − y⟫`, `P` (for
`prox_{c g}`) is nonexpansive, `0 < c ≤ 2/L_f`, `P (x − c G x) = x ↔ x ∈ argmin (f + g)`,
`argmin (f + g) ≠ ∅`, and `Gω` (for `∇ω`) satisfies the gradient inequality and the
`σ`-strong-convexity/`L`-smoothness inequality; `0 < s ≤ 2/(L + σ)`. Run Algorithm 2:
`y n = x (n+1) + θ n • (x (n+1) − x n)`, `z n = (1 − α n) • y n + α n • (y n − s • Gω (y n))`,
`w n = (1 − β n) • z n + β n • P (z n − c • G (z n))`,
`x (n+2) = (1 − γ n) • w n + γ n • P (w n − c • G (w n))`, under (C1)–(C3) of Theorem 1 and
`0 ≤ θ n`, `θ n ‖x (n+1) − x n‖ ≤ α n τ n`. Then `x n → ă` where `ă ∈ argmin (f + g)` and
`ω ă ≤ ω p` for every `p ∈ argmin (f + g)`.

The paper takes `s ∈ (0, 2/(L_ω + σ))`; the closed endpoint is allowed here. -/
theorem ibigmspa_converges {f g ω : E → ℝ} {G P Gω : E → E} {Lf c σ L s : ℝ}
    (hLf : 0 < Lf) (hc : 0 < c) (hcL : c ≤ 2 / Lf)
    (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ Lf * ⟪G x - G y, x - y⟫)
    (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (hFixArg : ∀ x, P (x - c • G x) = x ↔ ∀ y, f x + g x ≤ f y + g y)
    (hne : ∃ x, ∀ y, f x + g x ≤ f y + g y)
    (hσ : 0 < σ) (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ 2 / (L + σ))
    (hωgrad : ∀ x y, ω x + ⟪Gω x, y - x⟫ ≤ ω y)
    (hco : ∀ x y, σ * L / (σ + L) * ‖x - y‖ ^ 2 + 1 / (σ + L) * ‖Gω x - Gω y‖ ^ 2 ≤
      ⟪Gω x - Gω y, x - y⟫)
    {x y z w : ℕ → E} {θ α β γ τ : ℕ → ℝ} {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (hβlo : ∀ n, a₁ ≤ β n) (hβhi : ∀ n, β n ≤ a₂) (ha₂ : a₂ < 1)
    (hα0 : ∀ n, 0 < α n) (hα1 : ∀ n, α n < 1) (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1)
    (hαlim : Tendsto α atTop (𝓝 0)) (hαs : ¬ Summable α)
    (hτ0 : ∀ n, 0 < τ n) (hτlim : Tendsto τ atTop (𝓝 0))
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ : ∀ n, θ n * ‖x (n + 1) - x n‖ ≤ α n * τ n)
    (hy : ∀ n, y n = x (n + 1) + θ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - α n) • y n + α n • (y n - s • Gω (y n)))
    (hw : ∀ n, w n = (1 - β n) • z n + β n • P (z n - c • G (z n)))
    (hx : ∀ n, x (n + 2) = (1 - γ n) • w n + γ n • P (w n - c • G (w n))) :
    ∃ q, (∀ y, f q + g q ≤ f y + g y) ∧
      (∀ p, (∀ y, f p + g p ≤ f y + g y) → ω q ≤ ω p) ∧ Tendsto x atTop (𝓝 q) := by
  obtain ⟨hk0, hk1, hS⟩ := gradStep_contraction hσ hL hs hsL hco
  have hT := forwardBackward_nonexpansive hLf hc.le hcL hG hP
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨q, hqT, hqvi, hlim⟩ := ivmspa_converges (T := fun v => P (v - c • G v))
    (S := fun v => v - s • Gω v) hT ⟨p₀, (hFixArg p₀).2 hp₀⟩ hk0 hk1 hS ha₁ hβlo hβhi ha₂
    hα0 hα1 hγ0 hγ1 hαlim hαs hτ0 hτlim hθ0 hθ hy hz hw hx
  refine ⟨q, (hFixArg q).1 hqT, fun p hp => ?_, hlim⟩
  have hvi := hqvi p ((hFixArg p).2 hp)
  have hvi' : (q - s • Gω q) - q = -(s • Gω q) := by abel
  rw [hvi', inner_neg_left, real_inner_smul_left] at hvi
  have hpos : 0 ≤ ⟪Gω q, p - q⟫ := by
    by_contra hneg
    have := mul_pos hs (neg_pos.2 (not_le.1 hneg))
    linarith
  linarith [hωgrad q p]

/-- **Theorem 2 of Janngam et al. (2023) with the paper's inertial parameter**, finite
dimension, fixed step `c`. Same as `ibigmspa_converges`, but `θₙ` is the one of Algorithm 1
(`p₁ = 1`, `pₙ₊₁ = (1 + √(1 + 4pₙ²))/2`, `θₙ = (pₙ − 1)/pₙ₊₁` if `xₙ = xₙ₋₁`, else
`min{(pₙ − 1)/pₙ₊₁, αₙτₙ/‖xₙ − xₙ₋₁‖}`), with the index shift of `ivmspa_converges_paper`. -/
theorem ibigmspa_converges_paper {f g ω : E → ℝ} {G P Gω : E → E} {Lf c σ L s : ℝ}
    (hLf : 0 < Lf) (hc : 0 < c) (hcL : c ≤ 2 / Lf)
    (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ Lf * ⟪G x - G y, x - y⟫)
    (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (hFixArg : ∀ x, P (x - c • G x) = x ↔ ∀ y, f x + g x ≤ f y + g y)
    (hne : ∃ x, ∀ y, f x + g x ≤ f y + g y)
    (hσ : 0 < σ) (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ 2 / (L + σ))
    (hωgrad : ∀ x y, ω x + ⟪Gω x, y - x⟫ ≤ ω y)
    (hco : ∀ x y, σ * L / (σ + L) * ‖x - y‖ ^ 2 + 1 / (σ + L) * ‖Gω x - Gω y‖ ^ 2 ≤
      ⟪Gω x - Gω y, x - y⟫)
    {x y z w : ℕ → E} {p θ α β γ τ : ℕ → ℝ} {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (hβlo : ∀ n, a₁ ≤ β n) (hβhi : ∀ n, β n ≤ a₂) (ha₂ : a₂ < 1)
    (hα0 : ∀ n, 0 < α n) (hα1 : ∀ n, α n < 1) (hγ0 : ∀ n, 0 < γ n) (hγ1 : ∀ n, γ n < 1)
    (hαlim : Tendsto α atTop (𝓝 0)) (hαs : ¬ Summable α)
    (hτ0 : ∀ n, 0 < τ n) (hτlim : Tendsto τ atTop (𝓝 0))
    (hp0 : p 0 = 1) (hp : ∀ n, p (n + 1) = (1 + √(1 + 4 * p n ^ 2)) / 2)
    (hθdef : ∀ n, θ n = if ‖x (n + 1) - x n‖ = 0 then (p n - 1) / p (n + 1)
      else min ((p n - 1) / p (n + 1)) (α n * τ n / ‖x (n + 1) - x n‖))
    (hy : ∀ n, y n = x (n + 1) + θ n • (x (n + 1) - x n))
    (hz : ∀ n, z n = (1 - α n) • y n + α n • (y n - s • Gω (y n)))
    (hw : ∀ n, w n = (1 - β n) • z n + β n • P (z n - c • G (z n)))
    (hx : ∀ n, x (n + 2) = (1 - γ n) • w n + γ n • P (w n - c • G (w n))) :
    ∃ q, (∀ y, f q + g q ≤ f y + g y) ∧
      (∀ p, (∀ y, f p + g p ≤ f y + g y) → ω q ≤ ω p) ∧ Tendsto x atTop (𝓝 q) := by
  have hspec : ∀ n, 0 ≤ θ n ∧ θ n * ‖x (n + 1) - x n‖ ≤ α n * τ n := fun n => by
    rw [hθdef n]
    exact theta_spec (fista_seq_ge_one hp0 hp n).2
      (mul_nonneg (hα0 n).le (hτ0 n).le) (norm_nonneg _)
  exact ibigmspa_converges hLf hc hcL hG hP hFixArg hne hσ hL hs hsL hωgrad hco ha₁ hβlo hβhi
    ha₂ hα0 hα1 hγ0 hγ1 hαlim hαs hτ0 hτlim (fun n => (hspec n).1) (fun n => (hspec n).2)
    hy hz hw hx

end FixLean
