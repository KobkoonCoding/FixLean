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
