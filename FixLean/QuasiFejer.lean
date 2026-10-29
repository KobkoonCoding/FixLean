import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Quasi-Fejér convergence of real sequences

If `a n ≥ 0` and `a (n+1) ≤ (1 + ε n) * a n + δ n` with `ε n, δ n ≥ 0` summable, then `a n`
converges. This is the scalar core of quasi-Fejér monotonicity arguments
(B. T. Polyak, *Introduction to Optimization*, Optimization Software, New York, 1987,
Section 2.2 (lemmas on numerical sequences); deterministic case of Robbins–Siegmund (1971); see also P. L. Combettes, *Quasi-Fejérian analysis of some optimization
algorithms*, Stud. Comput. Math. 8 (2001) 115–152).
-/

open Filter Topology Finset

namespace FixLean

/-- A real sequence that is bounded below and satisfies `a (n+1) ≤ a n + c n` with `c n ≥ 0`
summable converges. -/
theorem exists_tendsto_of_succ_le_add {a c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n) (hc : Summable c)
    (hbdd : BddBelow (Set.range a)) (h : ∀ n, a (n + 1) ≤ a n + c n) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  obtain ⟨m, hm⟩ := hbdd
  set ψ : ℕ → ℝ := fun n => a n - ∑ k ∈ range n, c k with hψ
  have hanti : Antitone ψ := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hψ, sum_range_succ]
    linarith [h n]
  have hψbdd : BddBelow (Set.range ψ) := by
    refine ⟨m - ∑' k, c k, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : ∑ k ∈ range n, c k ≤ ∑' k, c k := hc.sum_le_tsum (range n) (fun i _ => hc0 i)
    have h2 : m ≤ a n := hm ⟨n, rfl⟩
    simp only [hψ]
    linarith
  refine ⟨(⨅ i, ψ i) + ∑' k, c k, ?_⟩
  refine ((tendsto_atTop_ciInf hanti hψbdd).add hc.hasSum.tendsto_sum_nat).congr fun n => ?_
  simp only [hψ]
  ring

/-- Explicit bound `a n ≤ (a 0 + ∑_{k<n} δ k) * exp (∑_{k<n} ε k)` for quasi-Fejér sequences. -/
lemma quasiFejer_bound {a ε δ : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hε : ∀ n, 0 ≤ ε n)
    (hδ : ∀ n, 0 ≤ δ n) (h : ∀ n, a (n + 1) ≤ (1 + ε n) * a n + δ n) (n : ℕ) :
    a n ≤ (a 0 + ∑ k ∈ range n, δ k) * Real.exp (∑ k ∈ range n, ε k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set A := a 0 + ∑ k ∈ range n, δ k with hA
    set E := Real.exp (∑ k ∈ range n, ε k) with hE'
    have hE : 1 ≤ E := Real.one_le_exp (sum_nonneg fun k _ => hε k)
    have he : 1 + ε n ≤ Real.exp (ε n) := by linarith [Real.add_one_le_exp (ε n)]
    have he1 : 1 ≤ Real.exp (ε n) := Real.one_le_exp (hε n)
    have h1 : (1 + ε n) * a n ≤ Real.exp (ε n) * (A * E) :=
      mul_le_mul he ih (ha n) (by positivity)
    have h2 : δ n ≤ δ n * (E * Real.exp (ε n)) := by
      have : 1 ≤ E * Real.exp (ε n) := by nlinarith
      nlinarith [hδ n]
    rw [sum_range_succ, sum_range_succ, Real.exp_add]
    calc a (n + 1) ≤ (1 + ε n) * a n + δ n := h n
      _ ≤ Real.exp (ε n) * (A * E) + δ n * (E * Real.exp (ε n)) := add_le_add h1 h2
      _ = (A + δ n) * (E * Real.exp (ε n)) := by ring
      _ = _ := by rw [hA, hE']; ring

/-- **Quasi-Fejér convergence lemma.** Let `a n ≥ 0`, `ε n ≥ 0`, `δ n ≥ 0` with `∑ ε n < ∞` and
`∑ δ n < ∞`. If `a (n+1) ≤ (1 + ε n) * a n + δ n` for all `n`, then `(a n)` converges.

Source: B. T. Polyak, *Introduction to Optimization* (1987), Section 2.2 (lemmas on numerical
sequences); deterministic case of Robbins–Siegmund (1971). -/
theorem quasiFejer_converges {a ε δ : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hε : ∀ n, 0 ≤ ε n)
    (hεs : Summable ε) (hδ : ∀ n, 0 ≤ δ n) (hδs : Summable δ)
    (h : ∀ n, a (n + 1) ≤ (1 + ε n) * a n + δ n) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  set B : ℝ := (a 0 + ∑' k, δ k) * Real.exp (∑' k, ε k) with hB
  have hbound : ∀ n, a n ≤ B := by
    intro n
    have h1 := quasiFejer_bound ha hε hδ h n
    have hd : ∑ k ∈ range n, δ k ≤ ∑' k, δ k := hδs.sum_le_tsum (range n) (fun i _ => hδ i)
    have he : ∑ k ∈ range n, ε k ≤ ∑' k, ε k := hεs.sum_le_tsum (range n) (fun i _ => hε i)
    have hexp : Real.exp (∑ k ∈ range n, ε k) ≤ Real.exp (∑' k, ε k) := Real.exp_le_exp.2 he
    have hA : 0 ≤ a 0 + ∑ k ∈ range n, δ k := add_nonneg (ha 0) (sum_nonneg fun k _ => hδ k)
    calc a n ≤ _ := h1
      _ ≤ (a 0 + ∑' k, δ k) * Real.exp (∑' k, ε k) :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
  have hB0 : 0 ≤ B := (ha 0).trans (hbound 0)
  refine exists_tendsto_of_succ_le_add (c := fun n => B * ε n + δ n)
    (fun n => add_nonneg (mul_nonneg hB0 (hε n)) (hδ n)) ((hεs.mul_left B).add hδs)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ha n⟩ fun n => ?_
  have : ε n * a n ≤ ε n * B := mul_le_mul_of_nonneg_left (hbound n) (hε n)
  linarith [h n]

end FixLean
