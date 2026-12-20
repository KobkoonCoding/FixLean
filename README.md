# FixLean

FixLean is a Lean 4 library of convergence results for fixed-point algorithms used in convex
optimization: inertial, viscosity and bilevel iterations. It starts with the real-sequence lemmas
that almost every convergence proof for these methods relies on, convergence theorems for the
inertial Krasnoselskii–Mann, inertial forward–backward and viscosity iterations in finite
dimension, Theorem 1 of Janngam et al. (2023) on the inertial viscosity algorithm IVMSPA in finite
dimension with `C = E` (for a family `{Tₙ}` under condition (Z), and for `Tₙ ≡ T`), the fixed-step
finite-dimensional special case of its Theorem 2 on the bilevel version IBiG-MSPA, Theorem 1 of Wattanataweekul–Janngam–Suantai (2023) on the two-step inertial viscosity algorithm
MTIVA in finite dimension (for a family `{Tₙ}` under condition (Z), and for `Tₙ ≡ T`), the
finite-dimensional special case (`Tₙ ≡ T`) of Theorem 3.1 of Janngam–Suantai–Wattanataweekul (2025)
on the two-step inertial algorithm TIMSPA, weak convergence of the Krasnoselskii–Mann and
inertial Krasnoselskii–Mann iterations in an arbitrary real Hilbert space (with weak sequential
compactness, Opial's lemma and the demiclosedness principle), and a general LASSO weak-duality / duality-gap lemma with a hand-checked 2×2 instance over ℝ
(verified by `norm_num`; not yet a computable checker for solver output).
Every result is checked by the Lean kernel on top of [mathlib](https://github.com/leanprover-community/mathlib4).

This is an early release (v0.1). Statements are kept close to the published sources so that a
reader can compare them line by line.

## Results

| Lean name | Statement | Source |
|---|---|---|
| `FixLean.alvarez_attouch` | `φₙ ≥ 0`, `δₙ ≥ 0` summable, `0 ≤ θₙ ≤ θ̄ < 1`, `φₙ₊₁ − φₙ ≤ θₙ(φₙ − φₙ₋₁) + δₙ` ⇒ `Σ [φₙ₊₁ − φₙ]₊ < ∞` and `(φₙ)` converges | F. Alvarez, H. Attouch, Set-Valued Anal. 9 (2001) 3–11, proved inside the proof of Thm 2.1 (p. 6) |
| `FixLean.quasiFejer_converges` | `aₙ ≥ 0`, `aₙ₊₁ ≤ (1 + εₙ)aₙ + δₙ`, `εₙ, δₙ ≥ 0` summable ⇒ `(aₙ)` converges | Bauschke–Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed. (2017), Lemma 5.31 (case `βₙ = 0`) |
| `FixLean.xu_lemma` | `aₙ ≥ 0`, `aₙ₊₁ ≤ (1 − γₙ)aₙ + γₙbₙ + cₙ`, `γₙ ∈ [0,1]`, `Σγₙ = ∞`, `limsup bₙ ≤ 0`, `cₙ ≥ 0` summable ⇒ `aₙ → 0` | H.-K. Xu, J. London Math. Soc. (2) 66(1) (2002) 240–256, Lemma 2.5 |
| `FixLean.inertial_km_converges` | `E` finite-dimensional real inner product space, `T` nonexpansive with `Fix T ≠ ∅`, `wₙ = xₙ + αₙ(xₙ − xₙ₋₁)`, `xₙ₊₁ = (1 − λₙ)wₙ + λₙTwₙ`, `0 ≤ αₙ ≤ ᾱ < 1`, `0 < inf λₙ ≤ sup λₙ < 1`, `Σ αₙ‖xₙ − xₙ₋₁‖² < ∞` ⇒ `xₙ → q` with `Tq = q` | P.-E. Maingé, J. Comput. Appl. Math. 219 (2008) 223–236, Theorem 3.1 under (C2), with `T_k ≡ T` and in finite dimension |
| `FixLean.forward_step_averaged` | `G` `1/L`-co-coercive, `0 < γ < 2/L` ⇒ `I − γG = (1 − a)I + aN` with `a = γL/2 ∈ (0,1)` and `N` nonexpansive | Bauschke–Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed. (2017), Prop. 4.39 (with `β = 1/L`) |
| `FixLean.forwardBackward_nonexpansive` | `G` `1/L`-co-coercive, `P` nonexpansive (standing for `prox_{γg}`), `0 ≤ γ ≤ 2/L` ⇒ `P ∘ (I − γG)` nonexpansive | same |
| `FixLean.inertial_fb_converges` | inertial relaxed forward–backward `xₙ₊₁ = (1 − λₙ)wₙ + λₙP(wₙ − γGwₙ)` under the hypotheses of the two rows above and of `inertial_km_converges` ⇒ `xₙ → q` with `P(q − γGq) = q` | corollary of the row `inertial_km_converges` |
| `FixLean.viscosity_converges` | finite-dimensional, `T` nonexpansive with `Fix T ≠ ∅`, `h` a `k`-contraction, `xₙ₊₁ = αₙh(xₙ) + (1 − αₙ)Txₙ`, `αₙ ∈ [0,1]`, `αₙ → 0`, `Σαₙ = ∞`, `Σ\|αₙ₊₁ − αₙ\| < ∞` ⇒ `xₙ → q`, where `Tq = q` and `⟪h q − q, p − q⟫ ≤ 0` for all `p ∈ Fix T` (unique by `viscosity_point_unique`) | H.-K. Xu, J. Math. Anal. Appl. 298 (2004) 279–291, Theorem 3.2 (finite dimension, `C = E`, first branch of (H3)) |
| `FixLean.saejung_yotkaew` | `cₙ ≥ 0`, `tₙ ∈ [0,1]`, `Σtₙ = ∞`, `cₙ₊₁ ≤ (1 − tₙ)cₙ + tₙbₙ`, and `limsup b_{nᵢ} ≤ 0` for every subsequence with `liminf (c_{nᵢ+1} − c_{nᵢ}) ≥ 0` ⇒ `cₙ → 0` (also an `ε`–`δ` form, `saejung_yotkaew_eps`) | S. Saejung, P. Yotkaew, Nonlinear Anal. 75 (2012) 742–750, Lemma 2.6; Lemma 3 in Janngam et al. (2023) |
| `FixLean.ivmspa_converges_paper` (general-θ version `ivmspa_converges`) | Theorem 1 of Janngam et al. (2023) for IVMSPA (Algorithm 1) with `Tₙ ≡ T` in finite dimension with `C = E`: `yₙ = xₙ + θₙ(xₙ − xₙ₋₁)`, `zₙ = (1 − αₙ)yₙ + αₙSyₙ`, `wₙ = (1 − βₙ)zₙ + βₙTzₙ`, `xₙ₊₁ = (1 − γₙ)wₙ + γₙTwₙ`, `S` a `k`-contraction, (C1) `0 < a₁ ≤ βₙ ≤ a₂ < 1`, (C2) `αₙ, γₙ ∈ (0,1)`, `αₙ → 0`, `Σαₙ = ∞`, (C3) `τₙ → 0`, and the paper's `θₙ = min{(pₙ − 1)/pₙ₊₁, αₙτₙ/‖xₙ − xₙ₋₁‖}` (`ivmspa_converges` only needs `0 ≤ θₙ`, `θₙ‖xₙ − xₙ₋₁‖ ≤ αₙτₙ`) ⇒ `xₙ → ă` with `Tă = ă` and `⟪Să − ă, p − ă⟫ ≤ 0` for all `p ∈ Fix T` (i.e. `ă = P_{Fix T}Să`) | K. Janngam, S. Suantai, Y. J. Cho, A. Kaewkhao, R. Wattanataweekul, Mathematics 11(14) (2023) 3241, Theorem 1, https://doi.org/10.3390/math11143241 |
| `FixLean.ivmspa_family_converges_paper` (general-θ version `ivmspa_family_converges`) | Theorem 1 of Janngam et al. (2023) for a **family** `{Tₙ}` of nonexpansive maps in finite dimension, with `Γ = ⋂ Fix Tₙ ≠ ∅` and the paper's condition (Z) in its finite-dimensional form (norm cluster points; the paper uses weak cluster points) (`ZCondition`: every cluster point of a bounded `u` with `uₙ − Tₙuₙ → 0` lies in `Γ`) ⇒ `xₙ → ă ∈ Γ` with `⟪Să − ă, p − ă⟫ ≤ 0` for all `p ∈ Γ`. `zCondition_const` proves (Z) for `Tₙ ≡ T` (the `Tₙ ≡ T` case of Remark 1) and `ivmspa_converges'` recovers the constant case; the formalized instances of (Z) are `zCondition_const`, `zCondition_of_NST`, `zCondition_relaxed` and `zCondition_proxGrad` (see the `zCondition_*` rows); the prox-gradient family with varying `prox_{cₙg}` and `cₙ → c` (the paper's Lemma 1) is not formalized | same paper, Theorem 1 and Remark 1 |
| `FixLean.zCondition_of_NST` | `T` nonexpansive, `Fix T ⊆ ⋂ Fix Tₙ`, and NST-condition (I) (bounded `u`, `uₙ − Tₙuₙ → 0` ⇒ `uₙ − Tuₙ → 0`) ⇒ condition (Z) | Janngam et al. (2023), Remark 1 (NST part) |
| `FixLean.zCondition_relaxed` | `Tₙ = (1 − λₙ)I + λₙT` with `T` nonexpansive and `λₙ ≥ λ > 0` satisfies (Z) (`λₙ ≤ 1` is only needed for nonexpansiveness, `relaxed_nonexpansive`, when plugging into the family theorems) (`relaxed_fixed_iff`: `Fix Tₙ = Fix T`) | — |
| `FixLean.zCondition_proxGrad` | `Tₙ = P∘(I − cₙG)` with a **fixed** nonexpansive `P` standing in for `prox_{cₙg}`, `G` `1/L`-co-coercive, `cₙ → c ∈ [0, 2/L]`, and `Fix T ⊆ ⋂ Fix Tₙ` assumed (`T = P∘(I − cG)`) ⇒ (Z), via `‖Tₙu − Tu‖ ≤ \|cₙ − c\|‖Gu‖` | this repo (cf. Janngam et al. 2023, Lemma 1) |
| `FixLean.theta_spec`, `FixLean.fista_seq_ge_one` | the paper's `θₙ = min{(pₙ − 1)/pₙ₊₁, αₙτₙ/‖xₙ − xₙ₋₁‖}` with `p₁ = 1`, `pₙ₊₁ = (1 + √(1 + 4pₙ²))/2` satisfies `0 ≤ θₙ` and `θₙ‖xₙ − xₙ₋₁‖ ≤ αₙτₙ` | same paper, Algorithm 1 |
| `FixLean.gradStep_contraction` | `σL/(σ+L)‖x−y‖² + 1/(σ+L)‖∇ωx−∇ωy‖² ≤ ⟪∇ωx−∇ωy, x−y⟫`, `σ, L > 0`, `0 < s ≤ 2/(L+σ)` ⇒ `I − s∇ω` is a contraction with constant `√(1 − 2sσL/(σ+L)) < 1` | Proposition 1 in Janngam et al. (2023), from S. Sabach, S. Shtern, SIAM J. Optim. 27 (2017) 640–660, Proposition 3, Eq. (2.9) |
| `FixLean.ibigmspa_converges_paper` (general-θ version `ibigmspa_converges`) | Theorem 2 of Janngam et al. (2023) (Algorithm 2, bilevel `min ω` over `argmin (f+g)`) in finite dimension with a fixed step `c ∈ (0, 2/L_f]` and `s ∈ (0, 2/(L+σ)]` (the closed endpoint `s = 2/(L+σ)` generalises the paper's open interval): under (C1)–(C3) and the paper's `θₙ` (`ibigmspa_converges` allows any `θ` with `0 ≤ θₙ`, `θₙ‖xₙ−xₙ₋₁‖ ≤ αₙτₙ`, which covers the paper's `θₙ` via `theta_spec`), `xₙ → ă` with `ă ∈ argmin (f+g)` and `ω(ă) ≤ ω(p)` for all `p ∈ argmin (f+g)`. Assumed, not derived: co-coercivity of `∇f`, nonexpansive `P` for `prox_{cg}`, `Fix (P∘(I−c∇f)) = argmin (f+g)`, and the two first-order inequalities for `ω` | same paper, Theorem 2 |
| `FixLean.mtiva_converges_paper` (general version `mtiva_converges`) | Theorem 1 of Wattanataweekul–Janngam–Suantai (2023) for the two-step inertial viscosity algorithm MTIVA with `Tₙ ≡ T` in finite dimension: `wₙ = xₙ + ϑₙ(xₙ − xₙ₋₁) + δₙ(xₙ₋₁ − xₙ₋₂)`, `zₙ = (1 − γₙ)Twₙ + γₙF(wₙ)`, `xₙ₊₁ = (1 − βₙ)Twₙ + βₙTzₙ`, `ϑₙ, δₙ` from (13)–(14), `F` a `k`-contraction, (C1) `τₙ/γₙ → 0`, (C2) `0 < ε₁ ≤ βₙ ≤ ε₂ < 1`, (C3) `γₙ ∈ (0,1)`, `γₙ → 0`, `Σγₙ = ∞` ⇒ `xₙ → p̆` with `Tp̆ = p̆` and `⟪Fp̆ − p̆, p − p̆⟫ ≤ 0` for all `p ∈ Fix T`. Start values `x₋₁, x₀, x₁` are `x 0, x 1, x 2` (index shift by one) | R. Wattanataweekul, K. Janngam, S. Suantai, Mathematics 11(16) (2023) 3518, Theorem 1, https://doi.org/10.3390/math11163518 |
| `FixLean.mtiva_family_converges_paper` (general version `mtiva_family_converges`) | Theorem 1 of Wattanataweekul–Janngam–Suantai (2023) for a **family** `{Tₙ}` of nonexpansive maps in finite dimension with `Γ = ⋂ Fix Tₙ ≠ ∅` and condition (Z) in its finite-dimensional form (norm cluster points; the paper uses weak cluster points) (`ZCondition`), same algorithm and conditions as the MTIVA row; `mtiva_converges'` recovers the constant case; the formalized instances of (Z) are `zCondition_const`, `zCondition_of_NST`, `zCondition_relaxed` and `zCondition_proxGrad` (see the `zCondition_*` rows); the prox-gradient family with varying `prox_{cₙg}` and `cₙ → c` (the paper's Lemma 1) is not formalized | same paper, Theorem 1 |
| `FixLean.audit_eq19_step_fails` | the step in (19) of that proof, with `δₙ ≤ 0` in place of `\|δₙ\|`, fails in general (statement-audit finding 2) | — |
| `FixLean.timspa_converges_paper` (general version `timspa_converges`) | Theorem 3.1 (with Lemmas 3.1–3.2) of Janngam–Suantai–Wattanataweekul (2025) for TIMSPA with `Tₙ ≡ T` in finite dimension: `yₙ = (1 − βₙ)xₙ + βₙTxₙ`, `zₙ = (1 − αₙ)yₙ + αₙTyₙ`, `xₙ₊₁ = zₙ + θₙ(zₙ − zₙ₋₁) + δₙ(zₙ₋₁ − zₙ₋₂)` with `θₙ, δₙ` from Step 2, `αₙ ∈ [0,1]` arbitrary, (C1) `Στₙ < ∞`, (C2) `0 < a₁ ≤ βₙ ≤ a₂ < 1` ⇒ `xₙ → x*` with `Tx* = x*`. Start values `z₋₁, z₀, x₁` are `z 0, z 1, x 0` (index shift by one). The paper allows a family `{Tₙ}` under NST-condition (I) and proves weak convergence in Hilbert space; boundedness of `μₙ, ρₙ` is not needed here | K. Janngam, S. Suantai, R. Wattanataweekul, AIMS Mathematics 10(3) (2025) 6209–6232, Theorem 3.1, https://doi.org/10.3934/math.2025283 |
| `FixLean.lasso_weak_duality` | `\|(Aᵀu)ⱼ\| ≤ μ` for all `j` ⇒ `−⟨u, b⟩ − ½‖u‖² ≤ ½‖Ax − b‖² + μ‖x‖₁` for all `x` | standard Fenchel duality |
| `FixLean.lasso_gap_certificate` | dual-feasible `u` and `f(x̂) − D(u) ≤ ε` ⇒ `f(x̂) ≤ f(x) + ε` for all `x` | standard |
| `FixLean.ex_exact_minimizer`, `FixLean.ex_eps_minimizer` | for `A = [[2,1],[1,3]]`, `b = (3,1)`, `μ = 1`: `(6/5, 0)` is an exact minimizer and `(1, 0)` is `1/10`-optimal, both certified with `u = (−3/5, 1/5)` by `norm_num` in exact arithmetic | — |

### Real Hilbert spaces (infinite-dimensional)

`H` is a real Hilbert space (`[InnerProductSpace ℝ H] [CompleteSpace H]`); no separability or
finite dimension is assumed. Weak convergence is `WeakTendsto x p : ∀ y, ⟪xₙ, y⟫ → ⟪p, y⟫`
(our own definition, shown equal to convergence in mathlib's `WeakSpace ℝ H` by
`weakTendsto_iff_tendsto_weakSpace`).

| Lean name | Statement | Source |
|---|---|---|
| `FixLean.WeakTendsto.bounded` | weakly convergent sequences are bounded | uniform boundedness (mathlib's `banach_steinhaus`) |
| `FixLean.exists_weakTendsto_subseq` (separable case `exists_weakTendsto_subseq_of_separable`) | every bounded sequence has a weakly convergent subsequence | mathlib's sequential Banach–Alaoglu (`WeakDual.isSeqCompact_closedBall`) + Fréchet–Riesz, then reduction to the closed span of the sequence |
| `FixLean.opial` | `C ≠ ∅`, `‖xₙ − p‖` converges for every `p ∈ C`, every weak sequential cluster point of `(xₙ)` lies in `C` ⇒ `xₙ ⇀ p` for some `p ∈ C` | Bauschke–Combettes (2017), Lemma 2.47 |
| `FixLean.demiclosed` | `T` nonexpansive, `xₙ ⇀ p`, `xₙ − Txₙ → 0` ⇒ `Tp = p` | F. E. Browder, Bull. Amer. Math. Soc. 74 (1968) 660–665, Theorem 3(a); Bauschke–Combettes (2017), Cor. 4.28 (here only at `0` and with `T : H → H`) |
| `FixLean.km_weak_converges` | `T` nonexpansive with `Fix T ≠ ∅`, `xₙ₊₁ = (1 − αₙ)xₙ + αₙTxₙ`, `a ≤ αₙ ≤ 1 − a` for some `a > 0` ⇒ `xₙ ⇀ p` with `Tp = p` | S. Reich, J. Math. Anal. Appl. 67 (1979) 274–276, Theorem 2; Bauschke–Combettes (2017), Thm 5.15 (Groetsch). Here: Hilbert space, `T : H → H`, and `αₙ ∈ [a, 1 − a]` instead of `Σαₙ(1 − αₙ) = ∞` |
| `FixLean.inertial_km_weak_converges` | the hypotheses of `inertial_km_converges`, with `H` a real Hilbert space ⇒ `xₙ ⇀ q` with `Tq = q` | Maingé (2008), Theorem 3.1 under (C2), with `T_k ≡ T` |
| `FixLean.weakTendsto_iff_tendsto_weakSpace` | `WeakTendsto x p ↔ xₙ → p` in `WeakSpace ℝ H` | — |

Helper results: `exists_tendsto_of_succ_le_add`, `quasiFejer_bound`, `xu_unrolled`,
`norm_sq_inertial`, `norm_sq_convex_comb`, `inertial_km_step`, `tendsto_zero_of_norm_sq`,
`forward_step_sq_le`, `convex_fixedPoints`, `isClosed_fixedPoints`, `exists_viscosity_point`,
`relaxed_fixed_iff`, `relaxed_nonexpansive`, `lipschitz_of_cocoercive`, `WeakTendsto.unique`,
`WeakTendsto.comp`, `weakTendsto_of_tendsto`, `WeakTendsto.add_tendsto_zero`,
`eq_of_weak_cluster`, `km_step`, `topDualPairing_flip_injective`.

IVMSPA differs from the paper's Theorem 1 by specialising (finite dimension, `C = E`, `Tₙ ≡ T`)
or by mild generalisation (`0 ≤ k < 1` instead of `0 < k < 1`; `ivmspa_converges` allows any
`θₙ` with the one property the proof uses). `Tₙ ≡ T` is a substantial specialisation, removed in
`FixLean/IVMSPAFamily.lean`, which covers a family `{Tₙ}` under condition (Z). Theorem 2 is formalized only with a fixed step `c`;
the paper's varying `cₙ` (a genuine family `Tₙ`) is not covered.
`NOTES/statement-audit.md` records four findings, all in papers co-authored by the
repository's authors: a harmless index swap in the proof of Janngam et al. (2023), Theorem 1; a
sign error (`δₙ` for `|δₙ|`) in inequality (19) of Wattanataweekul et al. (2023), which does not
affect that theorem; and two condition-label typos in Janngam–Suantai–Wattanataweekul (2025)
(results unaffected).

Notes on the formal statements:
* Sequences are indexed from `0`, so a recurrence written in a paper with `n − 1, n, n + 1` appears
  here with `n, n + 1, n + 2`. Each docstring states the shift.
* `Σγₙ = ∞` is written `¬ Summable γ`; for nonnegative `γ` this is equivalent.
* `limsup bₙ ≤ 0` is written `∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε`, which avoids the junk values of
  `limsup` for unbounded real sequences.
* Maingé proves weak convergence in a Hilbert space. `inertial_km_converges` is the
  finite-dimensional case (norm convergence); `inertial_km_weak_converges` is the Hilbert-space
  version with `T_k ≡ T`. The viscosity theorem and the theorems of Janngam et al. and
  Wattanataweekul et al. are still finite-dimensional only (their sources work in Hilbert space).
* mathlib has neither a proximal operator nor the Baillon–Haddad theorem. The forward–backward
  results therefore take the gradient as a map `G` assumed `1/L`-co-coercive
  (`‖G x − G y‖² ≤ L⟪G x − G y, x − y⟫`) and the prox step as a nonexpansive map `P`. That fixed
  points of `P ∘ (I − γG)` are minimizers of `f + g` is not formalized yet.
* The LASSO file is a general weak-duality / gap lemma plus a hand-checked 2×2 instance over `ℝ`
  via `norm_num`. It is not yet a computable checker for solver output.
* Every theorem and lemma number in the tables was checked against the original paper or book
  in November 2026. Citations that could not be checked against a primary source were removed.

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
'FixLean.saejung_yotkaew' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ivmspa_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.theta_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.fista_seq_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.gradStep_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ibigmspa_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ivmspa_converges_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.viscosity_point_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.mtiva_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.mtiva_converges_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.audit_eq19_step_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ibigmspa_converges_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.timspa_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.timspa_converges_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ivmspa_family_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ivmspa_family_converges_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.zCondition_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.ivmspa_converges'' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.mtiva_family_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.mtiva_family_converges_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.mtiva_converges'' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.zCondition_of_NST' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.zCondition_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.zCondition_proxGrad' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.WeakTendsto.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.exists_weakTendsto_subseq_of_separable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.exists_weakTendsto_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.opial' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.demiclosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.km_weak_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.inertial_km_weak_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'FixLean.weakTendsto_iff_tendsto_weakSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Verification

On 3 November 2026 K. Janngam, a co-author of all three source papers, checked every statement
in the repository against its source, and every cited theorem and lemma number was checked
against the original paper or book. Every result is checked by the Lean kernel: the repository
contains no `sorry` and no added axioms, and the axiom check above shows that only Lean's three
standard axioms are used.

## License

Apache-2.0. Copyright 2026 Kobkoon Janngam.
