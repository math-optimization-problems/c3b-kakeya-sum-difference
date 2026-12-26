# Kakeya-Type Sum-Difference Constant (`C_3b`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of upper and lower bounds on the Kakeya-type sum-difference constant $C_{3b} = \mathrm{SD}(\{0, 1, \infty\}; -1)$ (`teorth/optimizationproblems` constant `3b`).

## Contents

| Directory | Bound | Palomar Config | Documentation |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | `C_3b <= 414/227` | `upper-bound-lean/comparator.json` | [`upper-bound-lean/README.md`](upper-bound-lean/README.md) |
| [`lower-bound-lean/`](lower-bound-lean/) | `C_3b >= log_2(2 * sqrt(3))` | `lower-bound-lean/comparator.json` | [`lower-bound-lean/README.md`](lower-bound-lean/README.md) |

## Building

```bash
cd upper-bound-lean && lake exe cache get && lake build
cd ../lower-bound-lean && lake exe cache get && lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-4.0](LICENSE) (Creative Commons Attribution-NonCommercial 4.0 International).
