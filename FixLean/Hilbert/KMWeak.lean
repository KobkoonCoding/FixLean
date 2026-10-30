import FixLean.Hilbert.Opial
import FixLean.Hilbert.Demiclosed
import FixLean.InertialKM

/-!
# Weak convergence of the Krasnoselskii–Mann iteration in a real Hilbert space

Let `H` be a separable real Hilbert space, `T : H → H` nonexpansive with a fixed point, and
`x (n+1) = (1 - α n) • x n + α n • T (x n)` with `a ≤ α n ≤ 1 - a` for some `a > 0`. Then `x n`
converges weakly to a fixed point of `T` (`km_weak_converges`).

The proof is the standard one: Fejér monotonicity with respect to `Fix T`, asymptotic regularity
`x n - T (x n) → 0`, the demiclosedness principle (`demiclosed`) and Opial's lemma (`opial`).

Source: S. Reich, *Weak convergence theorems for nonexpansive mappings in Banach spaces*,
J. Math. Anal. Appl. 67 (1979) 274–276 (Hilbert-space special case); see also H. H. Bauschke,
P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed.,
Springer 2017, Theorem 5.15 (to be checked). Reich's theorem allows `∑ α n (1 - α n) = ∞`;
here we take the common special case `α n ∈ [a, 1 - a]`. Separability is assumed because our
weak sequential compactness (`exists_weakTendsto_subseq`) uses it.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One Krasnoselskii–Mann step around a fixed point `p`:
`‖x (n+1) - p‖² ≤ ‖x n - p‖² - α (1 - α) ‖x n - T (x n)‖²` for `0 ≤ α`. -/
lemma km_step {T : H → H} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {p : H} (hp : T p = p)
    {u : H} {t : ℝ} (ht : 0 ≤ t) :
    ‖((1 - t) • u + t • T u) - p‖ ^ 2 ≤ ‖u - p‖ ^ 2 - t * (1 - t) * ‖u - T u‖ ^ 2 := by
  have e1 : ((1 - t) • u + t • T u) - p = (1 - t) • (u - p) + t • (T u - p) := by module
  have e := norm_sq_convex_comb (u - p) (T u - p) t
  rw [show (u - p) - (T u - p) = u - T u by abel, ← e1] at e
  have hTu : ‖T u - p‖ ≤ ‖u - p‖ := by simpa [hp] using hT u p
  have hsq : ‖T u - p‖ ^ 2 ≤ ‖u - p‖ ^ 2 := by gcongr
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hsq ht]

/-- **Krasnoselskii–Mann theorem, weak convergence (Reich).** Let `H` be a separable real
Hilbert space and `T : H → H` nonexpansive with at least one fixed point. If
`x (n+1) = (1 - α n) • x n + α n • T (x n)` with `a ≤ α n ≤ 1 - a` for some `a > 0`, then `x n`
converges weakly (`WeakTendsto`: `⟪x n, y⟫ → ⟪p, y⟫` for all `y`) to a fixed point `p` of `T`. -/
theorem km_weak_converges [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : H → H}
    (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) (hFix : ∃ p, T p = p) {x : ℕ → H} {α : ℕ → ℝ}
    {a : ℝ} (ha : 0 < a) (hlo : ∀ n, a ≤ α n) (hhi : ∀ n, α n ≤ 1 - a)
    (hx : ∀ n, x (n + 1) = (1 - α n) • x n + α n • T (x n)) :
    ∃ p, T p = p ∧ WeakTendsto x p := by
  have hα0 : ∀ n, 0 ≤ α n := fun n => ha.le.trans (hlo n)
  have step : ∀ p, T p = p → ∀ n,
      ‖x (n + 1) - p‖ ^ 2 ≤ ‖x n - p‖ ^ 2 - α n * (1 - α n) * ‖x n - T (x n)‖ ^ 2 :=
    fun p hp n => by rw [hx n]; exact km_step hT hp (hα0 n)
  have hR0 : ∀ n, 0 ≤ α n * (1 - α n) * ‖x n - T (x n)‖ ^ 2 := fun n =>
    mul_nonneg (mul_nonneg (hα0 n) (by linarith [hhi n])) (sq_nonneg _)
  -- Fejér monotonicity: `‖x n - p‖` converges for every fixed point `p`
  have hconv : ∀ p, T p = p → ∃ r, Tendsto (fun n => ‖x n - p‖) atTop (𝓝 r) := by
    intro p hp
    have hanti : Antitone fun n => ‖x n - p‖ := antitone_nat_of_succ_le fun n => by
      have h := step p hp n
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [hR0 n])
    exact ⟨_, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩⟩
  -- asymptotic regularity: `x n - T (x n) → 0`
  obtain ⟨p0, hp0⟩ := hFix
  obtain ⟨r0, hr0⟩ := hconv p0 hp0
  have ha2 : 0 < a * a := mul_pos ha ha
  have hres : Tendsto (fun n => x n - T (x n)) atTop (𝓝 0) := by
    have hU := (((hr0.pow 2).sub ((hr0.comp (tendsto_add_atTop_nat 1)).pow 2)).div_const (a * a))
    rw [sub_self, zero_div] at hU
    refine tendsto_zero_of_norm_sq (squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hU)
    rw [le_div_iff₀ ha2]
    have hc : a * a ≤ α n * (1 - α n) :=
      mul_le_mul (hlo n) (by linarith [hhi n]) ha.le (hα0 n)
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x n - T (x n)‖)
    simp only [Function.comp_apply]
    linarith [step p0 hp0 n]
  -- Opial's lemma with `C = Fix T`; cluster points are fixed points by demiclosedness
  obtain ⟨p, hp, hw⟩ := opial (C := {p | T p = p}) ⟨p0, hp0⟩ hconv
    (fun q φ hφ hq => demiclosed hT hq (hres.comp hφ.tendsto_atTop))
  exact ⟨p, hp, hw⟩

end FixLean
