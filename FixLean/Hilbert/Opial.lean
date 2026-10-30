import FixLean.Hilbert.WeakCompact

/-!
# Opial's lemma in a separable real Hilbert space

Let `C` be a nonempty set and `x : ℕ → H` a sequence such that
* `‖x n - p‖` converges for every `p ∈ C`, and
* every weak sequential cluster point of `x` lies in `C`.

Then `x` converges weakly to a point of `C` (`opial`).

Source: Z. Opial, *Weak convergence of the sequence of successive approximations for
nonexpansive mappings*, Bull. Amer. Math. Soc. 73 (1967) 591–597; in the form of
H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
Spaces*, 2nd ed., Springer 2017, Lemma 2.47 (to be checked). Separability is assumed because
our weak sequential compactness (`exists_weakTendsto_subseq`) uses it.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `‖x n - p‖` and `‖x n - p'‖` converge and `x` has weak subsequential limits `p` and `p'`,
then `p = p'`. -/
lemma eq_of_weak_cluster {x : ℕ → H} {p p' : H} {r r' : ℝ}
    (hr : Tendsto (fun n => ‖x n - p‖) atTop (𝓝 r))
    (hr' : Tendsto (fun n => ‖x n - p'‖) atTop (𝓝 r'))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hp : WeakTendsto (x ∘ φ) p) (hp' : WeakTendsto (x ∘ ψ) p') : p = p' := by
  -- `‖x n - p‖² - ‖x n - p'‖² = -2⟪x n, p - p'⟫ + ‖p‖² - ‖p'‖²`
  have e : ∀ n, ‖x n - p‖ ^ 2 - ‖x n - p'‖ ^ 2 = -2 * ⟪x n, p - p'⟫ + ‖p‖ ^ 2 - ‖p'‖ ^ 2 :=
    fun n => by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_comm (x n)]
      ring
  have hD : Tendsto (fun n => ‖x n - p‖ ^ 2 - ‖x n - p'‖ ^ 2) atTop (𝓝 (r ^ 2 - r' ^ 2)) :=
    (hr.pow 2).sub (hr'.pow 2)
  have lim : ∀ (χ : ℕ → ℕ) (q : H), StrictMono χ → WeakTendsto (x ∘ χ) q →
      -2 * ⟪q, p - p'⟫ + ‖p‖ ^ 2 - ‖p'‖ ^ 2 = r ^ 2 - r' ^ 2 := by
    intro χ q hχ hq
    refine tendsto_nhds_unique ?_ (hD.comp hχ.tendsto_atTop)
    have := (((hq (p - p')).const_mul (-2)).add_const (‖p‖ ^ 2)).sub_const (‖p'‖ ^ 2)
    simpa only [Function.comp_def, e] using this
  have h1 := lim φ p hφ hp
  have h2 := lim ψ p' hψ hp'
  have h3 : ⟪p - p', p - p'⟫ = 0 := by rw [inner_sub_left]; linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- **Opial's lemma.** In a separable real Hilbert space, let `C` be nonempty and let `x` be a
sequence such that `‖x n - p‖` converges for every `p ∈ C` and every weak sequential cluster point
of `x` (weak limit of a subsequence `x ∘ φ`, `φ` strictly increasing) lies in `C`. Then `x`
converges weakly to a point of `C`. -/
theorem opial [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {C : Set H}
    (hC : C.Nonempty) {x : ℕ → H}
    (hconv : ∀ p ∈ C, ∃ r, Tendsto (fun n => ‖x n - p‖) atTop (𝓝 r))
    (hclust : ∀ (q : H) (φ : ℕ → ℕ), StrictMono φ → WeakTendsto (x ∘ φ) q → q ∈ C) :
    ∃ p ∈ C, WeakTendsto x p := by
  obtain ⟨p0, hp0⟩ := hC
  obtain ⟨r0, hr0⟩ := hconv p0 hp0
  -- `x` is bounded
  have hb : ∀ ns : ℕ → ℕ, ∃ C', ∀ n, ‖x (ns n)‖ ≤ C' := fun ns => by
    obtain ⟨M, hM⟩ := hr0.bddAbove_range
    exact ⟨M + ‖p0‖, fun n => by
      have h1 : ‖x (ns n) - p0‖ ≤ M := hM ⟨ns n, rfl⟩
      have h2 := norm_le_norm_add_norm_sub' (x (ns n)) p0
      linarith⟩
  -- a first weak cluster point `q ∈ C`
  obtain ⟨q, φ, hφ, hq⟩ := exists_weakTendsto_subseq (x := x) (by simpa using hb id)
  have hqC := hclust q φ hφ hq
  obtain ⟨rq, hrq⟩ := hconv q hqC
  refine ⟨q, hqC, fun y => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  -- every subsequence has a further subsequence converging weakly to `q`
  obtain ⟨χ₁, hχ₁, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨q', χ₂, hχ₂, hq'⟩ := exists_weakTendsto_subseq (x := x ∘ ns ∘ χ₁)
    (by simpa [Function.comp_def] using hb (ns ∘ χ₁))
  have hmono' : StrictMono (ns ∘ χ₁ ∘ χ₂) := hmono.comp hχ₂
  have hq'C := hclust q' (ns ∘ χ₁ ∘ χ₂) hmono' hq'
  obtain ⟨rq', hrq'⟩ := hconv q' hq'C
  have hqq : q' = q := eq_of_weak_cluster hrq' hrq hmono' hφ hq' hq
  subst hqq
  exact ⟨χ₁ ∘ χ₂, hq' y⟩

end FixLean
