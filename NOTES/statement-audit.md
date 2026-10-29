# Statement audit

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
  `ă ∈ Fix Tₙ`. The Lean proof (`FixLean/IVMSPA.lean`) uses the order of Algorithm 1.
- Found by: the supervisor session, while reading the paper for formalization (30 Oct 2026).

## 2. Wattanataweekul–Janngam–Suantai (2023), proof of Theorem 1, inequality (19)

- Source: R. Wattanataweekul, K. Janngam, S. Suantai, *A Novel Two-Step Inertial Viscosity
  Algorithm for Bilevel Optimization Problems Applied to Image Recovery*, Mathematics 11(16)
  (2023) 3518, https://doi.org/10.3390/math11163518.
- Location: inequality (19) in the proof of Theorem 1.
- Finding (confirmed): (19) writes `‖wₙ − p̆‖ ≤ ‖xₙ − p̆‖ + ϑₙ‖xₙ − xₙ₋₁‖ + δₙ‖xₙ₋₁ − xₙ₋₂‖`.
  By (14), `δₙ = max{−ρₙ, −τₙ/‖xₙ₋₁ − xₙ₋₂‖} ≤ 0`, so the triangle inequality gives `|δₙ|` (that is,
  `−δₙ`) in the last term, not `δₙ`. The step as written is not valid in general: in `ℝ` with
  `a = b = 0`, `c = 1`, `ϑ = 0`, `δ = −1` the left side is `1` and the right side is `−1`
  (Lean: `FixLean.audit_eq19_step_fails`).
- Effect: none on the theorem. With `|δₙ|` the bound becomes
  `‖wₙ − p̆‖ ≤ ‖xₙ − p̆‖ + ϑₙ‖xₙ − xₙ₋₁‖ + |δₙ|‖xₙ₋₁ − xₙ₋₂‖ ≤ ‖xₙ − p̆‖ + 2τₙ`, since
  `|δₙ|‖xₙ₋₁ − xₙ₋₂‖ ≤ τₙ` by (14), and the rest of the proof goes through. `FixLean/MTIVA.lean`
  proves Theorem 1 (finite dimension, `Tₙ ≡ T`) along this corrected route.
- Found by: the supervisor session (flagged as possible); confirmed during formalization
  (30 Oct 2026).
