import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Xu's lemma

Let `a n ≥ 0` satisfy `a (n+1) ≤ (1 - γ n) * a n + γ n * b n + c n`, where `γ n ∈ [0, 1]`,
`∑ γ n = ∞`, `limsup b n ≤ 0` and `c n ≥ 0` with `∑ c n < ∞`. Then `a n → 0`.

Source: H.-K. Xu, *Iterative algorithms for nonlinear operators*, J. London Math. Soc. (2) 66
(2002) 240–256, Lemma 2.5 (lemma number to be checked against the paper). It is the standard tool for strong convergence of viscosity and
Halpern-type iterations.
-/

open Filter Topology Finset

namespace FixLean

/-- Unrolled bound: if `e (n+1) ≤ (1 - γ n) * e n + c n` with `e, c ≥ 0` and `γ n ∈ [0, 1]`, then
`e n ≤ exp (-∑_{k<n} γ k) * e 0 + ∑_{k<n} c k`. -/
lemma xu_unrolled {e γ c : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hγ0 : ∀ n, 0 ≤ γ n)
    (hγ1 : ∀ n, γ n ≤ 1) (hc : ∀ n, 0 ≤ c n)
    (h : ∀ n, e (n + 1) ≤ (1 - γ n) * e n + c n) (n : ℕ) :
    e n ≤ Real.exp (-∑ k ∈ range n, γ k) * e 0 + ∑ k ∈ range n, c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hX : 0 ≤ Real.exp (-∑ k ∈ range n, γ k) * e 0 := mul_nonneg (Real.exp_pos _).le (he 0)
    have hC : 0 ≤ ∑ k ∈ range n, c k := sum_nonneg fun k _ => hc k
    have h1γ : 0 ≤ 1 - γ n := by linarith [hγ1 n]
    have hexp : 1 - γ n ≤ Real.exp (-γ n) := by linarith [Real.add_one_le_exp (-γ n)]
    have step1 : (1 - γ n) * e n ≤
        (1 - γ n) * (Real.exp (-∑ k ∈ range n, γ k) * e 0) + (1 - γ n) * ∑ k ∈ range n, c k := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left ih h1γ
    have step2 : (1 - γ n) * (Real.exp (-∑ k ∈ range n, γ k) * e 0) ≤
        Real.exp (-γ n) * (Real.exp (-∑ k ∈ range n, γ k) * e 0) :=
      mul_le_mul_of_nonneg_right hexp hX
    have step3 : (1 - γ n) * ∑ k ∈ range n, c k ≤ ∑ k ∈ range n, c k := by
      nlinarith [hγ0 n]
    have hsplit : Real.exp (-∑ k ∈ range (n + 1), γ k) =
        Real.exp (-γ n) * Real.exp (-∑ k ∈ range n, γ k) := by
      rw [sum_range_succ, ← Real.exp_add]; ring_nf
    rw [hsplit, sum_range_succ]
    nlinarith [h n]

/-- **Xu's lemma.** Let `a n ≥ 0`, `γ n ∈ [0, 1]` with `∑ γ n = ∞` (stated as `¬ Summable γ`),
let `b` satisfy `limsup b n ≤ 0` (stated as: for every `ε > 0`, eventually `b n ≤ ε`), and let
`c n ≥ 0` with `∑ c n < ∞`. If `a (n+1) ≤ (1 - γ n) * a n + γ n * b n + c n` for all `n`, then
`a n → 0`.

Source: H.-K. Xu, J. London Math. Soc. (2) 66(1) (2002) 240–256, Lemma 2.5 (lemma number to be
checked against the paper). -/
theorem xu_lemma {a γ b c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hγ0 : ∀ n, 0 ≤ γ n)
    (hγ1 : ∀ n, γ n ≤ 1) (hγs : ¬ Summable γ) (hb : ∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε)
    (hc0 : ∀ n, 0 ≤ c n) (hcs : Summable c)
    (h : ∀ n, a (n + 1) ≤ (1 - γ n) * a n + γ n * b n + c n) :
    Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le (ha n),
    fun u hu => ?_⟩
  set ε := u / 4 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hb ε hεpos)
  have htail := tendsto_sum_nat_add c
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((tendsto_order.1 htail).2 ε hεpos)
  set N := max N₁ N₂
  -- shifted sequences starting at `N`
  set e : ℕ → ℝ := fun j => max (a (j + N) - ε) 0 with he_def
  have he0 : ∀ j, 0 ≤ e j := fun j => le_max_right _ _
  have hrec : ∀ j, e (j + 1) ≤ (1 - γ (j + N)) * e j + c (j + N) := by
    intro j
    have hbj : b (j + N) ≤ ε := hN₁ _ (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
    have h1γ : 0 ≤ 1 - γ (j + N) := by linarith [hγ1 (j + N)]
    have hstep := h (j + N)
    have hm : (1 - γ (j + N)) * (a (j + N) - ε) ≤ (1 - γ (j + N)) * e j :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) h1γ
    have hnn : 0 ≤ (1 - γ (j + N)) * e j + c (j + N) :=
      add_nonneg (mul_nonneg h1γ (he0 j)) (hc0 _)
    have hγb : γ (j + N) * b (j + N) ≤ γ (j + N) * ε :=
      mul_le_mul_of_nonneg_left hbj (hγ0 _)
    apply max_le _ hnn
    rw [show j + 1 + N = j + N + 1 by ring]
    nlinarith
  have hun := xu_unrolled he0 (fun j => hγ0 (j + N)) (fun j => hγ1 (j + N))
    (fun j => hc0 (j + N)) hrec
  -- the tail sums of `c` after `N` are at most `ε`
  have hcN : Summable fun k => c (k + N) := (summable_nat_add_iff N).2 hcs
  have hCbound : ∀ j, ∑ k ∈ range j, c (k + N) ≤ ε := fun j =>
    (hcN.sum_le_tsum (range j) fun i _ => hc0 _).trans (hN₂ N (le_max_right _ _)).le
  -- `exp (-∑_{k<j} γ (k+N)) * e 0 → 0`
  have hγN : ¬ Summable fun k => γ (k + N) := fun hs => hγs ((summable_nat_add_iff N).1 hs)
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => hγ0 (k + N)).1 hγN
  have hlim : Tendsto (fun j => Real.exp (-∑ k ∈ range j, γ (k + N)) * e 0) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).mul_const (e 0)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hεpos)
  refine eventually_atTop.2 ⟨J + N, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + N := ⟨n - N, by omega⟩
  have hj : J ≤ j := by omega
  have h1 := hun j
  have h2 := hJ j hj
  have h3 := hCbound j
  have h4 : a (j + N) - ε ≤ e j := le_max_left _ _
  linarith

end FixLean
