# Statement audit

K. Janngam and S. Suantai, authors of this repository, are co-authors of all three audited
papers; this is a self-audit.

Findings from checking published statements and proofs while formalizing them. Each entry gives
the source, the location, what was found, and whether it affects the result.

## 1. Janngam–Suantai–Cho–Kaewkhao–Wattanataweekul (2023), proof of Theorem 1

- Source: K. Janngam, S. Suantai, Y. J. Cho, A. Kaewkhao, R. Wattanataweekul, *A Novel Inertial
  Viscosity Algorithm for Bilevel Optimization Problems Applied to Classification Problems*,
  Mathematics 11(14) (2023) 3241, https://doi.org/10.3390/math11143241.
- Location: the line after (9) in the proof of Theorem 1.
- Finding: it writes `‖xₙ₊₁ − ă‖ ≤ γₙ‖wₙ − ă‖ + (1 − γₙ)‖Tₙwₙ − ă‖`, with `γₙ` and `1 − γₙ`
  swapped relative to Algorithm 1 (`xₙ₊₁ = (1 − γₙ)wₙ + γₙTₙwₙ`).
- Effect: none. Both versions give `‖xₙ₊₁ − ă‖ ≤ ‖wₙ − ă‖` because `Tₙ` is nonexpansive and
  `ă ∈ Fix Tₙ`. The Lean proofs (`FixLean/IVMSPA.lean`, `FixLean/IVMSPAFamily.lean`) use the order of
  Algorithm 1.
- Found by: statement review (re-confirmed in a second independent review, 3 Nov 2026), while reading the paper for formalization (30 Oct 2026).
- Checked by: K. Janngam (co-author), 3 Nov 2026, against the published paper.

## 2. Wattanataweekul–Janngam–Suantai (2023), proof of Theorem 1, inequality (19)

- Source: R. Wattanataweekul, K. Janngam, S. Suantai, *A Novel Two-Step Inertial Viscosity
  Algorithm for Bilevel Optimization Problems Applied to Image Recovery*, Mathematics 11(16)
  (2023) 3518, https://doi.org/10.3390/math11163518.
- Location: inequality (19) in the proof of Theorem 1.
- Finding (confirmed): (19) writes `‖wₙ − p̆‖ ≤ ‖xₙ − p̆‖ + ϑₙ‖xₙ − xₙ₋₁‖ + δₙ‖xₙ₋₁ − xₙ₋₂‖`.
  By (14), `δₙ = max{−ρₙ, −τₙ/‖xₙ₋₁ − xₙ₋₂‖} ≤ 0`, so the triangle inequality gives `|δₙ|` (that is,
  `−δₙ`) in the last term, not `δₙ`. The step as written is not valid in general: in `ℝ` with
  `a = b = 0`, `c = 1`, `ϑ = 0`, `δ = −1` the left side is `1` and the right side is `−1`
  (Lean: `FixLean.audit_eq19_step_fails`). It also fails on an actual MTIVA run: take
  `x₁ = x₀ = p̆`, `x₋₁ ≠ x₀` and `τ₁ > 0`. Then `δ₁ = max{−ρ₁, −τ₁/‖x₀ − x₋₁‖} < 0` and
  `w₁ − p̆ = δ₁(x₀ − x₋₁)`, so the left side `‖w₁ − p̆‖ = |δ₁|‖x₀ − x₋₁‖ > 0`, while the written
  right side is `0 + ϑ₁·0 + δ₁‖x₀ − x₋₁‖ < 0`.
- Effect: none on the theorem. With `|δₙ|` the bound becomes
  `‖wₙ − p̆‖ ≤ ‖xₙ − p̆‖ + ϑₙ‖xₙ − xₙ₋₁‖ + |δₙ|‖xₙ₋₁ − xₙ₋₂‖ ≤ ‖xₙ − p̆‖ + 2τₙ`, since
  `|δₙ|‖xₙ₋₁ − xₙ₋₂‖ ≤ τₙ` by (14), and the rest of the proof goes through. `FixLean/MTIVA.lean`
  proves Theorem 1 (finite dimension, `Tₙ ≡ T`) along this corrected route, and
  `FixLean/MTIVAFamily.lean` does the same for a family `{Tₙ}` under condition (Z).
- Found by: statement review (flagged as possible); confirmed during formalization
  (30 Oct 2026).
- Checked by: K. Janngam (co-author), 3 Nov 2026, against the published paper.

## 3. Janngam–Suantai–Wattanataweekul (2025), proof of Lemma 3.2

- Source: K. Janngam, S. Suantai, R. Wattanataweekul, *A novel fixed-point based two-step
  inertial algorithm for convex minimization in deep learning data classification*, AIMS
  Mathematics 10(3) (2025) 6209–6232, https://doi.org/10.3934/math.2025283.
- Location: last step of the proof of Lemma 3.2 (p. 6216), "So, we get from (C3), (3.5), (3.6)
  and (3.10) that lim ‖Tₙxₙ − xₙ‖ = 0".
- Finding (confirmed, typo-level): only conditions (C1) and (C2) are stated (p. 6214). The step
  needs a positive lower bound on `βₙ(1 − βₙ)`, e.g. `a₁(1 − a₂)`, which follows from (C2). The label "(C3)"
  appears to be a mislabel of "(C2)".
- Effect: none on the result. `FixLean/TIMSPA.lean` uses (C2) at this step (`h35`, `hbm`).
- Found by: statement review (flagged as possible); confirmed against the PDF during
  formalization (30 Oct 2026).
- Checked by: K. Janngam (co-author), 3 Nov 2026, against the published paper.

## 4. Janngam–Suantai–Wattanataweekul (2025), Remark 3.2

- Source: as in finding 3.
- Location: Remark 3.2 (p. 6216), "From the condition (C2), we can choose νₙ in such a way that
  lim νₙ/eₙ = 0", where `νₙ = 2τₙ`.
- Finding (confirmed, typo-level): `νₙ = 2τₙ` is controlled by (C1) (`∑ τₙ < ∞`), not by (C2)
  (bounds on `βₙ`). The label "(C2)" appears to be a mislabel of "(C1)".
- Effect: none. Remark 3.2 is a comment on the convergence rate and is not used in Theorem 3.1;
  it is not formalized.
- Found by: statement review (re-confirmed in a second independent review, 3 Nov 2026) (flagged as possible); confirmed against the PDF during
  formalization (30 Oct 2026).
- Checked by: K. Janngam (co-author), 3 Nov 2026, against the published paper.

## 5. Janngam–Suantai–Cho–Kaewkhao–Wattanataweekul (2023), statement of Theorem 2

- Source: Mathematics 11(14) (2023) 3241, Theorem 2 (Algorithm 2, IBiG-MSPA).
- Finding: the printed theorem states no condition on the step sizes `cₙ`. The proof needs each
  `Tₙ = prox_{cₙg}(I − cₙ∇f)` to be nonexpansive, which holds for `cₙ ∈ (0, 2/L_f]`, and needs
  condition (Z), which Lemma 1 of the paper provides when `cₙ → c`.
- Effect: the theorem holds once these conditions are added. `FixLean/IBiGMSPA.lean` states its
  special case with a fixed step `c ∈ (0, 2/L_f]`, so it does not rely on the missing condition.
- Found by: independent statement review (3 Nov 2026). Checked by: K. Janngam (co-author),
  3 Nov 2026.

## 6. Wattanataweekul–Janngam–Suantai (2023), Lemma 3 and inequality (22)

- Source: Mathematics 11(16) (2023) 3518, Lemma 3 (the Saejung–Yotkaew lemma) as applied in (22).
- Finding: Lemma 3 is stated for `{bₙ} ⊂ ℝ₊`, but the `bₙ` used in (22) contains an inner product
  that can be negative. The original lemma (Saejung–Yotkaew 2012, Lemma 2.6) allows real `tₙ`, so
  the step is valid with the original statement.
- Effect: none. `FixLean.saejung_yotkaew` allows real `bₙ`.
- Found by: independent statement review (3 Nov 2026). Checked by: K. Janngam (co-author),
  3 Nov 2026; the Saejung–Yotkaew statement was checked against the original paper.

