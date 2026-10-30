import FixLean.Hilbert.WeakCompact
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# `WeakTendsto` is convergence in mathlib's weak topology

In a real Hilbert space, `WeakTendsto x p` (`⟪x n, y⟫ → ⟪p, y⟫` for all `y`) holds iff
`x n → p` in `WeakSpace ℝ H`, mathlib's weak topology (`weakTendsto_iff_tendsto_weakSpace`).
The proof uses the Fréchet–Riesz theorem: every continuous linear functional is `⟪q, ·⟫`.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous linear functionals separate points of a real inner product space. -/
lemma topDualPairing_flip_injective : Function.Injective (topDualPairing ℝ H).flip := by
  intro u v h
  have h' := LinearMap.congr_fun h (innerSL ℝ (u - v))
  simp only [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply] at h'
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, h', sub_self]

/-- **`WeakTendsto` agrees with mathlib's weak topology.** -/
theorem weakTendsto_iff_tendsto_weakSpace [CompleteSpace H] {x : ℕ → H} {p : H} :
    WeakTendsto x p ↔
      Tendsto (fun n => toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
  have key := WeakBilin.tendsto_iff_forall_eval_tendsto (l := atTop)
    (B := (topDualPairing ℝ H).flip) (f := fun n => toWeakSpace ℝ H (x n))
    (x := toWeakSpace ℝ H p) topDualPairing_flip_injective
  refine Iff.trans ?_ key.symm
  show _ ↔ ∀ f : StrongDual ℝ H, Tendsto (fun n => f (x n)) atTop (𝓝 (f p))
  constructor
  · intro h f
    have e : ∀ z, f z = ⟪z, (InnerProductSpace.toDual ℝ H).symm f⟫ := fun z => by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simp only [e]
    exact h _
  · intro h y
    have hy := h (innerSL ℝ y)
    simpa [real_inner_comm y] using hy

end FixLean
