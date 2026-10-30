import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Weak convergence and weak sequential compactness in a real Hilbert space

Weak convergence of a sequence is defined by testing against every vector:
`WeakTendsto x p ↔ ∀ y, ⟪x n, y⟫ → ⟪p, y⟫` (`WeakTendsto`). We do not use mathlib's `WeakSpace`.

* `WeakTendsto.unique`: weak limits are unique.
* `WeakTendsto.bounded`: weakly convergent sequences are bounded (via mathlib's
  Banach–Steinhaus theorem; needs `CompleteSpace H`).
* `exists_weakTendsto_subseq_of_separable`: in a **separable** real Hilbert space every bounded
  sequence has a weakly convergent subsequence. Proof: map `x n` to `⟪x n, ·⟫` in the weak-* dual,
  apply mathlib's sequential Banach–Alaoglu theorem (`WeakDual.isSeqCompact_closedBall`, which
  needs separability) and pull the limit back with the Fréchet–Riesz theorem
  (`InnerProductSpace.toDual`, which needs completeness).
* `exists_weakTendsto_subseq`: the same in an arbitrary real Hilbert space. Proof: apply the
  separable case in the closed linear span `K` of the sequence (separable, complete), and test
  against `y ∈ H` through the orthogonal projection onto `K`.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence of a sequence in a real inner product space: `⟪x n, y⟫ → ⟪p, y⟫` for
every `y`. -/
def WeakTendsto (x : ℕ → H) (p : H) : Prop :=
  ∀ y, Tendsto (fun n => ⟪x n, y⟫) atTop (𝓝 ⟪p, y⟫)

/-- Weak limits are unique. -/
lemma WeakTendsto.unique {x : ℕ → H} {p q : H} (hp : WeakTendsto x p) (hq : WeakTendsto x q) :
    p = q := by
  have h := tendsto_nhds_unique (hp (p - q)) (hq (p - q))
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, h, sub_self]

/-- A subsequence of a weakly convergent sequence converges weakly to the same limit. -/
lemma WeakTendsto.comp {x : ℕ → H} {p : H} (h : WeakTendsto x p) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : WeakTendsto (x ∘ φ) p :=
  fun y => (h y).comp hφ

/-- Norm convergence implies weak convergence. -/
lemma weakTendsto_of_tendsto {x : ℕ → H} {p : H} (h : Tendsto x atTop (𝓝 p)) :
    WeakTendsto x p :=
  fun _ => (continuous_id.inner continuous_const).tendsto p |>.comp h

/-- **Weakly convergent sequences are bounded** (uniform boundedness principle). -/
lemma WeakTendsto.bounded [CompleteSpace H] {x : ℕ → H} {p : H} (h : WeakTendsto x p) :
    ∃ C, ∀ n, ‖x n‖ ≤ C := by
  let g : ℕ → H →L[ℝ] ℝ := fun n => InnerProductSpace.toDual ℝ H (x n)
  have hpt : ∀ y, ∃ C, ∀ n, ‖g n y‖ ≤ C := fun y => by
    obtain ⟨C, hC⟩ := (h y).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨C, fun n => by simpa [g] using hC n⟩

/-- **Weak sequential compactness of bounded sets** in a separable real Hilbert space: every
bounded sequence has a weakly convergent subsequence. -/
theorem exists_weakTendsto_subseq_of_separable [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {x : ℕ → H} (hb : ∃ C, ∀ n, ‖x n‖ ≤ C) :
    ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakTendsto (x ∘ φ) p := by
  obtain ⟨C, hC⟩ := hb
  let f : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (x n))
  have hmem : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C :=
    fun n => by simpa [f] using hC n
  obtain ⟨a, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C hmem
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual a), φ, hφ, fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous y).tendsto a).comp hlim

/-- **Weak sequential compactness of bounded sets** in a real Hilbert space (no separability):
every bounded sequence has a weakly convergent subsequence. -/
theorem exists_weakTendsto_subseq [CompleteSpace H] {x : ℕ → H} (hb : ∃ C, ∀ n, ‖x n‖ ≤ C) :
    ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakTendsto (x ∘ φ) p := by
  obtain ⟨C, hC⟩ := hb
  set K := (Submodule.span ℝ (Set.range x)).topologicalClosure with hK
  have hsep : TopologicalSpace.IsSeparable (K : Set H) := by
    rw [hK, Submodule.topologicalClosure_coe]
    exact ((Set.countable_range x).isSeparable.span (R := ℝ)).closure
  have : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  have hmem : ∀ n, x n ∈ K := fun n =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  let u : ℕ → K := fun n => ⟨x n, hmem n⟩
  obtain ⟨p, φ, hφ, hw⟩ := exists_weakTendsto_subseq_of_separable (x := u) ⟨C, hC⟩
  refine ⟨(p : H), φ, hφ, fun y => ?_⟩
  have h := hw (K.orthogonalProjectionOnto y)
  simp only [Function.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
  exact h

end FixLean
