# C3bKakeya: Lower Bound `C_3b >= log_2(2 * sqrt(3))`

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C3bKakeya.c3b_kakeya_lower_bound`: the lower bound

$$C_{3b} \ge \log_2(2\sqrt{3}) = 1 + \frac{\log 3}{2 \log 2} \approx 1.79248125036\ldots > \frac{17924812}{10000000} > \frac{177898884}{100000000}$$

on the Kakeya-type sum–difference constant $C_{3b} = \mathrm{SD}(\{0, 1, \infty\}; -1)$ (`teorth/optimizationproblems` constant `3b`).

## Main Result

Using the same definitions (`graphSum`, `graphDiff`, `IsAdmissibleKakeyaExp`, `C_3b`) as the companion `upper-bound-lean` package, `Solution.lean` proves `C3bKakeya.c3b_kakeya_lower_bound`:

- Every admissible Kakeya sum–difference exponent satisfies `Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ c`.
- The admissible set `{c : ℝ | IsAdmissibleKakeyaExp c}` is `Nonempty` (witnessed by `c = 2`) and `BddBelow`.
- `Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ C_3b`.
- Explicit decimal consequences: `17924812 / 10000000 < C_3b` and `177898884 / 100000000 < C_3b`.

## Proof Architecture

- `Challenge.lean` — Statement of `graphSum`, `graphDiff`, `IsAdmissibleKakeyaExp`, `C_3b`, `TargetStatement`, and the target theorem `C3bKakeya.c3b_kakeya_lower_bound` (contains the single Comparator placeholder `sorry` and zero local imports).
- `Solution.lean` — Proof of `C3bKakeya.c3b_kakeya_lower_bound` (`0` `sorry`, does not import `Challenge.lean`).
- `C3bLower.lean` — Library root re-exporting all six proof modules.
- `C3bLower/Reduction.lean` — Base-$M$ Freiman embedding of finite subsets of $\mathbb{Z}^N$ into $\mathbb{R}$, plus admissibility of $c = 2$ and $1 \le c$.
- `C3bLower/TypeClass.lean` — Exact type-class cardinality bounds (without Stirling approximations), swap-bijection bounds, and permutation-invariant fiber bounds.
- `C3bLower/LinearHash.lean` — Random linear maps over `ZMod q` with deletion and pigeonhole extraction into a large partial sum–difference graph.
- `C3bLower/EntropyLimit.lean` — Discrete entropy-to-exponent fiber-subtraction inequality $2 H(X - Y) - H(X, Y) \le c \cdot (\max(H(X), H(Y), H(X + Y)) + H(X - Y) - H(X, Y))$ (assuming the right-hand entropy factor is strictly positive) for finitely supported laws on $\mathbb{Z}^2$.
- `C3bLower/DiscreteGaussian.lean` — Elementary finite-sum discrete Gaussian partition function and second-moment asymptotics.
- `C3bLower/GaussianLimit.lean` — Two-parity discrete Gaussian coupling $(X+Y, X-Y) = (2U+b, 2V+b)$ and limit passage yielding $\log_2(2\sqrt{3}) \le c$.

## Scope & Context

- `C_3b` is formalized as `sInf {c : ℝ | IsAdmissibleKakeyaExp c}`; attainment of the infimum is not asserted separately.
- This formalization proves the same lower bound $\log_2(2\sqrt{3})$ as Tristan Shin's draft (`[Shi2026-3b]`) and singletaps' repeated-GHZ formalization (`[ST2026-3b]`), using an independent elementary discrete-Gaussian and exact finite type-class proof in Lean 4.36.0 (without `MeasureTheory` or Stirling approximations); this exceeds the tabulated unstarred value `1.77898884` (`[MI2026]`) but is not a new numerical record.
- Comparator configuration is provided in `comparator.json`.

## Building

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial 4.0 International).
