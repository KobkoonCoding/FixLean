import FixLean.Xu
import FixLean.QuasiFejer

/-!
# The Saejung–Yotkaew lemma

Let `c n ≥ 0`, `t n ∈ [0, 1]` with `∑ t n = ∞`, and `c (n+1) ≤ (1 - t n) c n + t n b n`.
If `limsup b (n_i) ≤ 0` for every subsequence `(n_i)` with `liminf (c (n_i + 1) - c (n_i)) ≥ 0`,
then `c n → 0`.

Source: S. Saejung, P. Yotkaew, *Approximation of zeros of inverse strongly monotone operators
in Banach spaces*, Nonlinear Anal. 75 (2012) 724–750 (lemma number to be checked); quoted as
Lemma 3 in K. Janngam et al., Mathematics 11(14) (2023) 3241.

`saejung_yotkaew_eps` is a version with an `ε`–`δ` hypothesis that is convenient to verify;
`saejung_yotkaew` is the subsequence form of the paper and is derived from it.
-/

open Filter Topology

namespace FixLean

/-- **Saejung–Yotkaew lemma, `ε`–`δ` form.** Let `c n ≥ 0`, `t n ∈ [0, 1]`, `¬ Summable t`, and
`c (n+1) ≤ (1 - t n) c n + t n b n`. Assume that for every `ε > 0` there is `δ > 0` such that,
for all large `n`, `c (n+1) - c n ≥ -δ` implies `b n ≤ ε`. Then `c n → 0`. -/
theorem saejung_yotkaew_eps {c t b : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (ht0 : ∀ n, 0 ≤ t n)
    (ht1 : ∀ n, t n ≤ 1) (hts : ¬ Summable t)
    (h : ∀ n, c (n + 1) ≤ (1 - t n) * c n + t n * b n)
    (hb : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, -δ ≤ c (n + 1) - c n → b n ≤ ε) :
    Tendsto c atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le (hc n),
    fun u hu => ?_⟩
  set ε := u / 2 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hev⟩ := hb ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ j, e j = max (c (j + N) - ε) 0 := ⟨_, fun _ => rfl⟩
  have he0 : ∀ j, 0 ≤ e j := fun j => by rw [he]; exact le_max_right _ _
  have hej : ∀ j, c (j + N) - ε ≤ e j := fun j => by rw [he]; exact le_max_left _ _
  -- one step: either a contraction step, or a drop of `c` by more than `δ`
  have hstep : ∀ j, e (j + 1) ≤ e j ∧
      (e (j + 1) ≤ (1 - t (j + N)) * e j ∨ δ < c (j + N) - c (j + N + 1)) := by
    intro j
    have hn := hN (j + N) (Nat.le_add_left _ _)
    have hrec := h (j + N)
    have h1t : 0 ≤ 1 - t (j + N) := by linarith [ht1 (j + N)]
    have hej' := hej j
    rw [he (j + 1), show j + 1 + N = j + N + 1 by ring]
    by_cases hc' : -δ ≤ c (j + N + 1) - c (j + N)
    · have hbn := hn hc'
      have htb : t (j + N) * b (j + N) ≤ t (j + N) * ε := mul_le_mul_of_nonneg_left hbn (ht0 _)
      have hm : (1 - t (j + N)) * (c (j + N) - ε) ≤ (1 - t (j + N)) * e j :=
        mul_le_mul_of_nonneg_left hej' h1t
      have hle : max (c (j + N + 1) - ε) 0 ≤ (1 - t (j + N)) * e j :=
        max_le (by nlinarith) (mul_nonneg h1t (he0 j))
      have hle2 : (1 - t (j + N)) * e j ≤ e j := by nlinarith [he0 j, ht0 (j + N)]
      exact ⟨hle.trans hle2, Or.inl hle⟩
    · have hlt := not_le.1 hc'
      exact ⟨max_le (by linarith) (he0 j), Or.inr (by linarith)⟩
  -- `e` is antitone and bounded below, hence convergent, so its increments tend to `0`
  obtain ⟨L, hL⟩ := exists_tendsto_of_succ_le_add (c := fun _ => 0) (fun _ => le_rfl)
    summable_zero ⟨0, by rintro _ ⟨j, rfl⟩; exact he0 j⟩ fun j => by simpa using (hstep j).1
  have hdiff : Tendsto (fun j => e j - e (j + 1)) atTop (𝓝 0) := by
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat 1))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 hdiff).2 δ hδ)
  -- from index `J` on, every step is a contraction step
  have hcontr : ∀ j ≥ J, e (j + 1) ≤ (1 - t (j + N)) * e j := by
    intro j hj
    have h1t : 0 ≤ 1 - t (j + N) := by linarith [ht1 (j + N)]
    rcases (hstep j).2 with h' | h'
    · exact h'
    · by_cases hz : e (j + 1) = 0
      · rw [hz]; exact mul_nonneg h1t (he0 j)
      · exfalso
        have hpos : 0 < e (j + 1) := lt_of_le_of_ne (he0 _) (Ne.symm hz)
        have hpos' := hpos
        rw [he (j + 1)] at hpos'
        have hcpos : 0 < c (j + 1 + N) - ε := by
          rcases lt_max_iff.1 hpos' with h'' | h''
          · exact h''
          · exact absurd h'' (lt_irrefl 0)
        have heq : e (j + 1) = c (j + N + 1) - ε := by
          rw [he (j + 1), max_eq_left hcpos.le, show j + 1 + N = j + N + 1 by ring]
        have hd : e j - e (j + 1) < δ := hJ j hj
        linarith [hej j]
  -- apply Xu's lemma to the tail `e (· + J)`
  have hf := xu_lemma (a := fun i => e (i + J)) (γ := fun i => t (i + (J + N)))
    (b := fun _ => 0) (c := fun _ => 0) (fun i => he0 _) (fun i => ht0 _) (fun i => ht1 _)
    (fun hs => hts ((summable_nat_add_iff (J + N)).1 hs))
    (fun ε hε => Eventually.of_forall fun _ => hε.le) (fun _ => le_rfl) summable_zero
    (fun i => by
      have := hcontr (i + J) (Nat.le_add_left _ _)
      show e (i + 1 + J) ≤ (1 - t (i + (J + N))) * e (i + J) + t (i + (J + N)) * 0 + 0
      rw [show i + 1 + J = i + J + 1 by ring, show i + (J + N) = i + J + N by ring]
      simpa using this)
  obtain ⟨I, hI⟩ := eventually_atTop.1 ((tendsto_order.1 hf).2 ε hε)
  refine eventually_atTop.2 ⟨I + J + N, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + J + N := ⟨n - J - N, by omega⟩
  have h1 : e (i + J) < ε := hI i (by omega)
  have h2 := hej (i + J)
  linarith

/-- **Saejung–Yotkaew lemma** (subsequence form, as in Saejung–Yotkaew 2012 and Lemma 3 of
Janngam et al. 2023). Let `c n ≥ 0`, `t n ∈ [0, 1]`, `∑ t n = ∞` (`¬ Summable t`), and
`c (n+1) ≤ (1 - t n) c n + t n b n`. If for every strictly increasing `φ` with
`liminf (c (φ i + 1) - c (φ i)) ≥ 0` we have `limsup b (φ i) ≤ 0`, then `c n → 0`.

Here `liminf u ≥ 0` is written `∀ δ > 0, ∀ᶠ i, -δ ≤ u i` and `limsup v ≤ 0` is written
`∀ ε > 0, ∀ᶠ i, v i ≤ ε`. The source states `t n ∈ (0, 1)`; `[0, 1]` is allowed here. -/
theorem saejung_yotkaew {c t b : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (ht0 : ∀ n, 0 ≤ t n)
    (ht1 : ∀ n, t n ≤ 1) (hts : ¬ Summable t)
    (h : ∀ n, c (n + 1) ≤ (1 - t n) * c n + t n * b n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ δ > 0, ∀ᶠ i in atTop, -δ ≤ c (φ i + 1) - c (φ i)) →
        ∀ ε > 0, ∀ᶠ i in atTop, b (φ i) ≤ ε) :
    Tendsto c atTop (𝓝 0) := by
  refine saejung_yotkaew_eps hc ht0 ht1 hts h fun ε hε => ?_
  by_contra hcon
  have hfreq : ∀ i : ℕ, ∃ᶠ n in atTop,
      -(1 / ((i : ℝ) + 1)) ≤ c (n + 1) - c n ∧ ε < b n := by
    intro i
    have hδ : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h2 : ¬ ∀ᶠ n in atTop, (-(1 / ((i : ℝ) + 1)) ≤ c (n + 1) - c n → b n ≤ ε) :=
      fun hev => hcon ⟨_, hδ, hev⟩
    rw [not_eventually] at h2
    exact h2.mono fun n hn => ⟨(not_imp.1 hn).1, not_le.1 (not_imp.1 hn).2⟩
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hfreq
  have hlim : ∀ δ > 0, ∀ᶠ i in atTop, -δ ≤ c (φ i + 1) - c (φ i) := by
    intro δ hδ
    obtain ⟨I, hI⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.2 ⟨I, fun i hi => ?_⟩
    have hIi : (I : ℝ) ≤ i := by exact_mod_cast hi
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 / ((I : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [(hP i).1]
  obtain ⟨i, hi⟩ := ((hsub φ hφ hlim ε hε).and (Eventually.of_forall fun i => (hP i).2)).exists
  linarith [hi.1, hi.2]

end FixLean
