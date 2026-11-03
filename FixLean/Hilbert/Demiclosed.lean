import FixLean.Hilbert.WeakCompact

/-!
# The demiclosedness principle in a real Hilbert space

If `T : H → H` is nonexpansive, `x n ⇀ p` weakly and `x n - T (x n) → 0` in norm, then
`T p = p` (`demiclosed`). No separability is needed; completeness is used only to get
boundedness of the weakly convergent sequence from the Banach–Steinhaus theorem.

Source: F. E. Browder, *Semicontractive and semiaccretive nonlinear mappings in Banach spaces*,
Bull. Amer. Math. Soc. 74 (1968) 660–665; in the form of H. H. Bauschke, P. L. Combettes,
*Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer 2017,
Corollary 4.28; Browder's result is Theorem 3(a) there. The proof is the usual one through the identity
`‖x n - T p‖² = ‖x n - p‖² + 2⟪x n - p, p - T p⟫ + ‖p - T p‖²`.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Demiclosedness principle.** In a real Hilbert space, if `T` is nonexpansive,
`x n ⇀ p` weakly and `x n - T (x n) → 0`, then `p` is a fixed point of `T`. -/
theorem demiclosed [CompleteSpace H] {T : H → H} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {x : ℕ → H} {p : H} (hw : WeakTendsto x p)
    (hres : Tendsto (fun n => x n - T (x n)) atTop (𝓝 0)) : T p = p := by
  obtain ⟨M, hM⟩ := hw.bounded
  set K := M + ‖p‖ with hK
  set z := p - T p with hz
  have ha : ∀ n, ‖x n - p‖ ≤ K := fun n => (norm_sub_le _ _).trans (by linarith [hM n])
  set e := fun n => ‖x n - T (x n)‖ with he
  have he0 : Tendsto e atTop (𝓝 0) := by simpa using hres.norm
  -- key inequality: `‖p - T p‖² + 2⟪x n - p, p - T p⟫ ≤ 2 K e n + e n ²`
  have key : ∀ n, ‖z‖ ^ 2 + 2 * ⟪x n - p, z⟫ ≤ 2 * K * e n + e n ^ 2 := fun n => by
    have h1 : ‖x n - T p‖ ≤ e n + ‖x n - p‖ := by
      calc ‖x n - T p‖ = ‖(x n - T (x n)) + (T (x n) - T p)‖ := by congr 1; abel
        _ ≤ ‖x n - T (x n)‖ + ‖T (x n) - T p‖ := norm_add_le _ _
        _ ≤ e n + ‖x n - p‖ := add_le_add le_rfl (hT _ _)
    have h2 : ‖x n - T p‖ ^ 2 = ‖x n - p‖ ^ 2 + 2 * ⟪x n - p, z⟫ + ‖z‖ ^ 2 := by
      rw [show x n - T p = (x n - p) + z by rw [hz]; abel, norm_add_sq_real]
    have h3 : ‖x n - T p‖ ^ 2 ≤ (e n + ‖x n - p‖) ^ 2 := by gcongr
    have h4 : 0 ≤ e n := norm_nonneg _
    have h5 : e n * ‖x n - p‖ ≤ e n * K := mul_le_mul_of_nonneg_left (ha n) h4
    nlinarith
  have hL : Tendsto (fun n => ‖z‖ ^ 2 + 2 * ⟪x n - p, z⟫) atTop (𝓝 (‖z‖ ^ 2)) := by
    have h := ((hw z).sub_const ⟪p, z⟫).const_mul 2
    rw [sub_self, mul_zero] at h
    simpa [inner_sub_left] using h.const_add (‖z‖ ^ 2)
  have hR : Tendsto (fun n => 2 * K * e n + e n ^ 2) atTop (𝓝 0) := by
    simpa using (he0.const_mul (2 * K)).add (he0.pow 2)
  have hz0 : ‖z‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' hL hR key
  have : z = 0 := by
    rw [← norm_eq_zero]; nlinarith [norm_nonneg z]
  exact (sub_eq_zero.1 this).symm

end FixLean
