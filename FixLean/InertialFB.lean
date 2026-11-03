import FixLean.InertialKM
import FixLean.ForwardBackward

/-!
# Convergence of the relaxed inertial forward–backward iteration (finite dimension)

Applying `inertial_km_converges` to the forward–backward operator `T x = P (x - γ G x)`
(nonexpansive by `forwardBackward_nonexpansive`) gives convergence of the relaxed inertial
forward–backward method
`w n = x (n+1) + α n • (x (n+1) - x n)`,
`x (n+2) = (1 - λ n) • w n + λ n • P (w n - γ • G (w n))`
to a fixed point of `T`.

The result is stated for fixed points of `T`. When `G = ∇f` and `P = prox_{γ g}`, these
fixed points are exactly the minimizers of `f + g`; that identification is not formalized here.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace FixLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inertial forward–backward theorem (finite dimension).** Let `E` be a finite-dimensional
real inner product space, `G : E → E` with `‖G x - G y‖² ≤ L ⟪G x - G y, x - y⟫` (`L > 0`,
co-coercivity of `∇f`), `P : E → E` nonexpansive (standing for `prox_{γ g}`), `0 ≤ γ ≤ 2 / L`,
and assume `T x = P (x - γ G x)` has a fixed point. If
`x (n+2) = (1 - λ n) • w n + λ n • P (w n - γ • G (w n))` with
`w n = x (n+1) + α n • (x (n+1) - x n)`, `0 ≤ α n ≤ ᾱ < 1`, `0 < λ_lo ≤ λ n ≤ λ_hi < 1` and
`∑ α n ‖x (n+1) - x n‖² < ∞`, then `x n` converges to a fixed point of `T`.

The summability condition `∑ α n ‖x (n+1) - x n‖² < ∞` involves the iterates; in practice it is
enforced by choosing `α n` online from the iterates, e.g. `α n ≤ ε n / ‖x (n+1) - x n‖²` with
`∑ ε n < ∞`.

This is a corollary of `inertial_km_converges` (Maingé 2008, Theorem 3.1 (C2), with `T_k ≡ T`) and
`forwardBackward_nonexpansive`. -/
theorem inertial_fb_converges {G P : E → E} {L γ : ℝ} (hL : 0 < L) (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 2 / L) (hG : ∀ x y, ‖G x - G y‖ ^ 2 ≤ L * ⟪G x - G y, x - y⟫)
    (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) (hFix : ∃ p, P (p - γ • G p) = p)
    {x : ℕ → E} {α lam : ℕ → ℝ} {αbar lo hi : ℝ}
    (hα0 : ∀ n, 0 ≤ α n) (hα : ∀ n, α n ≤ αbar) (hαbar : αbar < 1)
    (hlo : 0 < lo) (hlam_lo : ∀ n, lo ≤ lam n) (hlam_hi : ∀ n, lam n ≤ hi) (hhi : hi < 1)
    (hx : ∀ n, x (n + 2) = (1 - lam n) • (x (n + 1) + α n • (x (n + 1) - x n)) +
      lam n • P ((x (n + 1) + α n • (x (n + 1) - x n)) -
        γ • G (x (n + 1) + α n • (x (n + 1) - x n))))
    (hsum : Summable fun n => α n * ‖x (n + 1) - x n‖ ^ 2) :
    ∃ q, P (q - γ • G q) = q ∧ Tendsto x atTop (𝓝 q) :=
  inertial_km_converges (T := fun z => P (z - γ • G z))
    (forwardBackward_nonexpansive hL hγ0 hγL hG hP) hFix hα0 hα hαbar hlo hlam_lo hlam_hi hhi
    hx hsum

end FixLean
