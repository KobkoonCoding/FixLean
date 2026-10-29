import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact duality-gap certificates for LASSO

For `A ∈ ℝ^{m×n}`, `b ∈ ℝ^m` and `μ ≥ 0`, the LASSO objective is
`f(x) = ½ ‖A x - b‖² + μ ‖x‖₁`. For every dual vector `u ∈ ℝ^m` with `‖Aᵀ u‖_∞ ≤ μ`, the dual
value `D(u) = -⟨u, b⟩ - ½ ‖u‖²` is a lower bound on `f` (weak duality). Hence a pair `(x̂, u)`
with `f(x̂) - D(u) ≤ ε` certifies that `x̂` is `ε`-optimal, and this can be checked in exact
rational arithmetic.

Scope: this file is a general weak-duality / duality-gap lemma together with a hand-checked 2×2
instance over `ℝ`, verified by `simp`/`norm_num` in exact arithmetic. It is not yet a computable
checker for solver output.
-/

open Finset

noncomputable section

namespace FixLean

variable {m n : ℕ}

/-- LASSO objective `½ ∑ᵢ ((A x)ᵢ - bᵢ)² + μ ∑ⱼ |xⱼ|`. -/
def lassoObj (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (μ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, (∑ j, A i j * x j - b i) ^ 2 + μ * ∑ j, |x j|

/-- LASSO dual function `-∑ᵢ uᵢ bᵢ - ½ ∑ᵢ uᵢ²` (valid on `‖Aᵀ u‖_∞ ≤ μ`). -/
def lassoDual (b : Fin m → ℝ) (u : Fin m → ℝ) : ℝ :=
  -(∑ i, u i * b i) - (1 / 2) * ∑ i, u i ^ 2

/-- **Weak duality for LASSO.** If `|(Aᵀ u)ⱼ| ≤ μ` for every `j`, then `D(u) ≤ f(x)` for every
`x`. -/
theorem lasso_weak_duality (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) {μ : ℝ} {u : Fin m → ℝ}
    (hu : ∀ j, |∑ i, A i j * u i| ≤ μ) (x : Fin n → ℝ) :
    lassoDual b u ≤ lassoObj A b μ x := by
  unfold lassoDual lassoObj
  -- Fenchel–Young for `½ t²`: `u r - ½ u² ≤ ½ r²`
  have h1 : ∑ i, (u i * (∑ j, A i j * x j - b i) - (1 / 2) * u i ^ 2) ≤
      (1 / 2) * ∑ i, (∑ j, A i j * x j - b i) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (∑ j, A i j * x j - b i - u i)]
  have e1 : ∑ i, (u i * (∑ j, A i j * x j - b i) - (1 / 2) * u i ^ 2) =
      ∑ i, u i * ∑ j, A i j * x j - ∑ i, u i * b i - (1 / 2) * ∑ i, u i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  -- dual feasibility: `(Aᵀ u)ⱼ xⱼ ≥ -μ |xⱼ|`
  have h2 : ∑ j, -(μ * |x j|) ≤ ∑ j, (∑ i, A i j * u i) * x j := by
    refine sum_le_sum fun j _ => ?_
    have habs : |(∑ i, A i j * u i) * x j| ≤ μ * |x j| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)
    linarith [neg_abs_le ((∑ i, A i j * u i) * x j)]
  have e2 : ∑ i, u i * ∑ j, A i j * x j = ∑ j, (∑ i, A i j * u i) * x j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have e3 : ∑ j, -(μ * |x j|) = -(μ * ∑ j, |x j|) := by rw [sum_neg_distrib, mul_sum]
  linarith

/-- **Duality-gap certificate.** If `u` is dual feasible (`|(Aᵀ u)ⱼ| ≤ μ`) and
`f(x̂) - D(u) ≤ ε`, then `f(x̂) ≤ f(x) + ε` for every `x`, i.e. `x̂` is `ε`-optimal. -/
theorem lasso_gap_certificate (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) {μ ε : ℝ}
    {u : Fin m → ℝ} (hu : ∀ j, |∑ i, A i j * u i| ≤ μ) (xhat : Fin n → ℝ)
    (hgap : lassoObj A b μ xhat - lassoDual b u ≤ ε) (x : Fin n → ℝ) :
    lassoObj A b μ xhat ≤ lassoObj A b μ x + ε := by
  linarith [lasso_weak_duality A b hu x]

/-! ### A 2×2 instance checked in exact arithmetic

`A = [[2, 1], [1, 3]]`, `b = (3, 1)`, `μ = 1`. The dual point `u = (-3/5, 1/5)` has
`Aᵀ u = (-1, 0)`, so it is feasible, and `D(u) = 7/5`. -/

/-- The data matrix `A = [[2, 1], [1, 3]]`. -/
def exA : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 3]]

/-- The data vector `b = (3, 1)`. -/
def exB : Fin 2 → ℝ := ![3, 1]

/-- The dual certificate `u = (-3/5, 1/5)`. -/
def exU : Fin 2 → ℝ := ![-3 / 5, 1 / 5]

lemma exU_feasible : ∀ j, |∑ i, exA i j * exU i| ≤ 1 := by
  intro j
  fin_cases j <;> simp [exA, exU, Fin.sum_univ_two] <;> norm_num [abs_le]

/-- `x̂ = (6/5, 0)` is an exact minimizer: the certificate has duality gap `0`. -/
theorem ex_exact_minimizer (x : Fin 2 → ℝ) :
    lassoObj exA exB 1 ![6 / 5, 0] ≤ lassoObj exA exB 1 x := by
  have h := lasso_gap_certificate exA exB (ε := 0) exU_feasible ![6 / 5, 0]
    (by simp [lassoObj, lassoDual, exA, exB, exU, Fin.sum_univ_two]; norm_num [abs_of_pos]) x
  linarith

/-- `x̂ = (1, 0)` is `1/10`-optimal (`f(x̂) = 3/2`, `D(u) = 7/5`). -/
theorem ex_eps_minimizer (x : Fin 2 → ℝ) :
    lassoObj exA exB 1 ![1, 0] ≤ lassoObj exA exB 1 x + 1 / 10 :=
  lasso_gap_certificate exA exB exU_feasible ![1, 0]
    (by simp [lassoObj, lassoDual, exA, exB, exU, Fin.sum_univ_two]; norm_num) x

end FixLean

end
