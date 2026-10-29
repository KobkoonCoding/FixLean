import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# The Alvarez–Attouch lemma for inertial schemes

Let `φ n ≥ 0`, `δ n ≥ 0` with `∑ δ n < ∞`, and `0 ≤ θ n ≤ θ̄ < 1`. If
`φ (n+2) - φ (n+1) ≤ θ n * (φ (n+1) - φ n) + δ n` for all `n`, then the positive
parts of the increments `[φ (n+1) - φ n]₊` are summable and `φ n` converges.

This is the standard lemma used to prove convergence of inertial
Krasnoselskii–Mann and inertial forward–backward iterations
(F. Alvarez, H. Attouch, Set-Valued Anal. 9(1–2) (2001) 3–11, proved inside the proof of
Thm 2.1).
-/

open Filter Topology Finset

namespace FixLean

/-- One-step bound on the positive part of the increments. -/
lemma pos_incr_rec {φ θ δ : ℕ → ℝ} {θbar : ℝ}
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ : ∀ n, θ n ≤ θbar) (hδ : ∀ n, 0 ≤ δ n)
    (h : ∀ n, φ (n + 2) - φ (n + 1) ≤ θ n * (φ (n + 1) - φ n) + δ n) (n : ℕ) :
    max (φ (n + 2) - φ (n + 1)) 0 ≤ θbar * max (φ (n + 1) - φ n) 0 + δ n := by
  have hθb : 0 ≤ θbar := (hθ0 0).trans (hθ 0)
  have hm : 0 ≤ max (φ (n + 1) - φ n) 0 := le_max_right _ _
  have h1 : θ n * (φ (n + 1) - φ n) ≤ θ n * max (φ (n + 1) - φ n) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (hθ0 n)
  have h2 : θ n * max (φ (n + 1) - φ n) 0 ≤ θbar * max (φ (n + 1) - φ n) 0 :=
    mul_le_mul_of_nonneg_right (hθ n) hm
  apply max_le
  · linarith [h n]
  · have := mul_nonneg hθb hm
    linarith [hδ n]

/-- **Alvarez–Attouch lemma.** Let `φ n ≥ 0` and `δ n ≥ 0` with `∑ δ n < ∞`, and let
`0 ≤ θ n ≤ θ̄ < 1`. If `φ (n+2) - φ (n+1) ≤ θ n * (φ (n+1) - φ n) + δ n` for every `n`, then
`∑ [φ (n+1) - φ n]₊ < ∞` and `(φ n)` converges to a real limit.

Source: F. Alvarez, H. Attouch, *An inertial proximal method for maximal monotone operators via
discretization of a nonlinear oscillator with damping*, Set-Valued Anal. 9(1–2) (2001) 3–11,
proved inside the proof of Thm 2.1. Indices are shifted by one relative to
the paper: our `φ n, φ (n+1), φ (n+2)` are the paper's `φ_{k-1}, φ_k, φ_{k+1}`. -/
theorem alvarez_attouch {φ θ δ : ℕ → ℝ} {θbar : ℝ}
    (hφ : ∀ n, 0 ≤ φ n) (hδ : ∀ n, 0 ≤ δ n) (hδs : Summable δ)
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ : ∀ n, θ n ≤ θbar) (hθbar : θbar < 1)
    (h : ∀ n, φ (n + 2) - φ (n + 1) ≤ θ n * (φ (n + 1) - φ n) + δ n) :
    Summable (fun n => max (φ (n + 1) - φ n) 0) ∧
      ∃ L, Tendsto φ atTop (𝓝 L) := by
  set a : ℕ → ℝ := fun n => max (φ (n + 1) - φ n) 0 with ha_def
  have ha0 : ∀ n, 0 ≤ a n := fun n => le_max_right _ _
  have hrec : ∀ n, a (n + 1) ≤ θbar * a n + δ n := fun n =>
    pos_incr_rec hθ0 hθ hδ h n
  set D : ℝ := ∑' n, δ n with hD
  have hδle : ∀ N, ∑ n ∈ range N, δ n ≤ D := fun N =>
    hδs.sum_le_tsum (range N) (fun i _ => hδ i)
  -- Partial sums of `a` are bounded.
  have hS : ∀ N, ∑ n ∈ range N, a n ≤ (a 0 + D) / (1 - θbar) := by
    intro N
    have hpos : 0 < 1 - θbar := by linarith
    rw [le_div_iff₀ hpos]
    have key : ∑ n ∈ range (N + 1), a n ≤ a 0 + θbar * ∑ n ∈ range N, a n +
        ∑ n ∈ range N, δ n := by
      rw [sum_range_succ']
      have : ∑ n ∈ range N, a (n + 1) ≤ ∑ n ∈ range N, (θbar * a n + δ n) :=
        sum_le_sum fun n _ => hrec n
      rw [sum_add_distrib, ← mul_sum] at this
      linarith
    have hmono : ∑ n ∈ range N, a n ≤ ∑ n ∈ range (N + 1), a n := by
      rw [sum_range_succ]; linarith [ha0 N]
    nlinarith [hδle N]
  have hsum : Summable a := summable_of_sum_range_le ha0 hS
  refine ⟨hsum, ?_⟩
  -- `ψ n = φ n - ∑_{k<n} a k` is antitone and bounded below.
  set ψ : ℕ → ℝ := fun n => φ n - ∑ k ∈ range n, a k with hψ
  have hψanti : Antitone ψ := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hψ, sum_range_succ]
    have : φ (n + 1) - φ n ≤ a n := le_max_left _ _
    linarith
  have hψbdd : BddBelow (Set.range ψ) := by
    refine ⟨-(∑' k, a k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : ∑ k ∈ range n, a k ≤ ∑' k, a k :=
      hsum.sum_le_tsum (range n) (fun i _ => ha0 i)
    simp only [hψ]
    linarith [hφ n]
  have hψlim := tendsto_atTop_ciInf hψanti hψbdd
  have hAlim : Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 (∑' k, a k)) :=
    hsum.hasSum.tendsto_sum_nat
  refine ⟨(⨅ i, ψ i) + ∑' k, a k, ?_⟩
  have := hψlim.add hAlim
  refine this.congr fun n => ?_
  simp only [hψ]
  ring

end FixLean
