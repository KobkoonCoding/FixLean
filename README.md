# FixLean

FixLean is a Lean 4 library of convergence results for fixed-point algorithms used in convex
optimization: inertial, viscosity and bilevel iterations. It starts with the real-sequence lemmas
that almost every convergence proof for these methods relies on, convergence theorems for the
inertial Krasnoselskii–Mann, inertial forward–backward and viscosity iterations in finite
dimension, and an exact-arithmetic duality-gap certificate for LASSO.
Every result is checked by the Lean kernel on top of [mathlib](https://github.com/leanprover-community/mathlib4).

This is an early release (v0.1). Statements are kept close to the published sources so that a
reader can compare them line by line.

## Results

| Lean name | Statement | Source |
|---|---|---|
| `FixLean.alvarez_attouch` | `φₙ ≥ 0`, `δₙ ≥ 0` summable, `0 ≤ θₙ ≤ θ̄ < 1`, `φₙ₊₁ − φₙ ≤ θₙ(φₙ − φₙ₋₁) + δₙ` ⇒ `Σ [φₙ₊₁ − φₙ]₊ < ∞` and `(φₙ)` converges | F. Alvarez, H. Attouch, Set-Valued Anal. 9(1–2) (2001) 3–11, proved inside the proof of Thm 2.1 |
| `FixLean.quasiFejer_converges` | `aₙ ≥ 0`, `aₙ₊₁ ≤ (1 + εₙ)aₙ + δₙ`, `εₙ, δₙ ≥ 0` summable ⇒ `(aₙ)` converges | B. T. Polyak, *Introduction to Optimization* (1987), Section 2.2 (lemmas on numerical sequences); deterministic case of Robbins–Siegmund (1971) |
| `FixLean.xu_lemma` | `aₙ ≥ 0`, `aₙ₊₁ ≤ (1 − γₙ)aₙ + γₙbₙ + cₙ`, `γₙ ∈ [0,1]`, `Σγₙ = ∞`, `limsup bₙ ≤ 0`, `cₙ ≥ 0` summable ⇒ `aₙ → 0` | H.-K. Xu, J. London Math. Soc. (2) 66(1) (2002) 240–256, Lemma 2.5 (lemma number to be checked against the paper) |
| `FixLean.inertial_km_converges` | `E` finite-dimensional real inner product space, `T` nonexpansive with `Fix T ≠ ∅`, `wₙ = xₙ + αₙ(xₙ − xₙ₋₁)`, `xₙ₊₁ = (1 − λₙ)wₙ + λₙTwₙ`, `0 ≤ αₙ ≤ ᾱ < 1`, `0 < inf λₙ ≤ sup λₙ < 1`, `Σ αₙ‖xₙ − xₙ₋₁‖² < ∞` ⇒ `xₙ → q` with `Tq = q` | adapted from P.-E. Maingé, J. Comput. Appl. Math. 219(1) (2008) 223–236, Section 3 (family `T_k ≡ T`, finite dimension; theorem number to be checked) |
| `FixLean.forward_step_averaged` | `G` `1/L`-co-coercive, `0 < γ < 2/L` ⇒ `I − γG = (1 − a)I + aN` with `a = γL/2 ∈ (0,1)` and `N` nonexpansive | Bauschke–Combettes, *Convex Analysis and Monotone Operator Theory*, 2nd ed. (2017), Prop. 4.39 (citation to be verified) |
| `FixLean.forwardBackward_nonexpansive` | `G` `1/L`-co-coercive, `P` nonexpansive (standing for `prox_{γg}`), `0 ≤ γ ≤ 2/L` ⇒ `P ∘ (I − γG)` nonexpansive | same |
| `FixLean.inertial_fb_converges` | inertial relaxed forward–backward `xₙ₊₁ = (1 − λₙ)wₙ + λₙP(wₙ − γGwₙ)` under the hypotheses of the two rows above and of `inertial_km_converges` ⇒ `xₙ → q` with `P(q − γGq) = q` | corollary of the row `inertial_km_converges` |
| `FixLean.viscosity_converges` | finite-dimensional, `T` nonexpansive with `Fix T ≠ ∅`, `h` a `k`-contraction, `xₙ₊₁ = αₙh(xₙ) + (1 − αₙ)Txₙ`, `αₙ ∈ [0,1]`, `αₙ → 0`, `Σαₙ = ∞`, `Σ\|αₙ₊₁ − αₙ\| < ∞` ⇒ `xₙ → q`, where `Tq = q` and `⟪h q − q, p − q⟫ ≤ 0` for all `p ∈ Fix T` | H.-K. Xu, J. Math. Anal. Appl. 298 (2004) 279–291, Thm 2.2 (citation to be verified) |
| `FixLean.lasso_weak_duality` | `\|(Aᵀu)ⱼ\| ≤ μ` for all `j` ⇒ `−⟨u, b⟩ − ½‖u‖² ≤ ½‖Ax − b‖² + μ‖x‖₁` for all `x` | standard Fenchel duality |
| `FixLean.lasso_gap_certificate` | dual-feasible `u` and `f(x̂) − D(u) ≤ ε` ⇒ `f(x̂) ≤ f(x) + ε` for all `x` | standard |
| `FixLean.ex_exact_minimizer`, `FixLean.ex_eps_minimizer` | for `A = [[2,1],[1,3]]`, `b = (3,1)`, `μ = 1`: `(6/5, 0)` is an exact minimizer and `(1, 0)` is `1/10`-optimal, both certified with `u = (−3/5, 1/5)` by `norm_num` in exact arithmetic | — |

Helper results: `exists_tendsto_of_succ_le_add`, `quasiFejer_bound`, `xu_unrolled`,
`norm_sq_inertial`, `norm_sq_convex_comb`, `inertial_km_step`, `tendsto_zero_of_norm_sq`,
`forward_step_sq_le`, `convex_fixedPoints`, `isClosed_fixedPoints`, `exists_viscosity_point`.

Notes on the formal statements:
* Sequences are indexed from `0`, so a recurrence written in a paper with `n − 1, n, n + 1` appears
  here with `n, n + 1, n + 2`. Each docstring states the shift.
* `Σγₙ = ∞` is written `¬ Summable γ`; for nonnegative `γ` this is equivalent.
* `limsup bₙ ≤ 0` is written `∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε`, which avoids the junk values of
  `limsup` for unbounded real sequences.
* Maingé proves weak convergence in a Hilbert space. FixLean proves the finite-dimensional case,
  where weak and norm convergence coincide. The Hilbert-space version is future work.
  The same holds for the viscosity theorem (Xu proves it in Hilbert space).
* mathlib has neither a proximal operator nor the Baillon–Haddad theorem. The forward–backward
  results therefore take the gradient as a map `G` assumed `1/L`-co-coercive
  (`‖G x − G y‖² ≤ L⟪G x − G y, x − y⟫`) and the prox step as a nonexpansive map `P`. That fixed
  points of `P ∘ (I − γG)` are minimizers of `f + g` is not formalized yet.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`) and the
mathlib version (`lakefile.toml`) are pinned.

```bash
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

## Axiom check

`scripts/Axioms.lean` prints the axioms that each main result depends on. None uses `sorry`.

```
'FixLean.alvarez_attouch' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.quasiFejer_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.xu_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.inertial_km_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.forward_step_averaged' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.forwardBackward_nonexpansive' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.inertial_fb_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.viscosity_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.lasso_weak_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.lasso_gap_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ex_exact_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ex_eps_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License

Apache-2.0. Copyright 2026 Kobkoon Janngam.
