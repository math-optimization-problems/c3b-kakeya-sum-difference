# C3bKakeya: All-Abelian-Groups Upper Bound `C_{3b} <= 414 / 227`

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C3bKakeya.c3b_kakeya_upper_bound`: an exact rational upper bound on the Kakeya-type sum–difference constant $C_{3b} = \mathrm{SD}(\{0, 1, \infty\}; -1)$ (`teorth/optimizationproblems` constant `3b`).

## Main Results

For every abelian group $G$ (without assuming the absence of $2$-torsion, valid simultaneously in $\mathbb{R}$, $\mathbb{Z}$, and $\mathbb{F}_2^n$), all finite subsets $A, B \subseteq G$, and every graph $E \subseteq A \times B$:

$$|A \stackrel{E}{-} B| \le |A|^{\frac{156}{227}} \cdot |B|^{\frac{144}{227}} \cdot |A \stackrel{E}{+} B|^{\frac{114}{227}} \le \max\bigl(|A|, |B|, |A \stackrel{E}{+} B|\bigr)^{\frac{414}{227}}.$$

Consequently,

$$1 \le C_{3b} \le \frac{414}{227} = 1.8237885462555\ldots < \frac{1823789}{1000000} < \frac{209357544569848128}{114631769327023765} = 1.8263483657\ldots$$

The proof is "pure-Shannon" in the sense that it uses only Shannon inequalities (submodularity) on an extended system of conditionally copied variables over exact $\mathbb{Z}$-span vertex-coordinate linear forms; no separately supplied non-Shannon inequality is used. It uses no $2$-torsion assumption, floating-point arithmetic, `sorry` (outside the `Challenge.lean` placeholder), `set_option`, or `native_decide`, under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Architecture

- `Challenge.lean` — Pure-Mathlib statement of `graphSum`, `graphDiff`, `IsAdmissibleKakeyaExp`, `C_3b`, `TargetStatement`, and `C3bKakeya.c3b_kakeya_upper_bound`.
- `Solution.lean` — Complete proof of `C3bKakeya.c3b_kakeya_upper_bound` without importing `Challenge.lean`.
- `C3bKakeya.lean` — Root library module re-exporting `Entropy`, `CopyTowerChecker`, `CertData`, and `Soundness`.
- `C3bKakeya/Entropy.lean` — Self-contained finite discrete Shannon entropy library (`FinProb`, chain rule, submodularity, conditional Copy Lemma).
- `C3bKakeya/CopyTowerChecker.lean` — Generic pure-$\mathbb{Z}$ vertex-coordinate copy-tower and Shannon submodularity checker (`checkC3bCert`).
- `C3bKakeya/CertData.lean` — Compact exact integer certificate for `414 / 227`, verified by Lean 4 kernel reduction (`rfl`).
- `C3bKakeya/Soundness.lean` — Soundness of `checkC3bCert` (`checkC3bCert_sound`) and all-abelian-groups combinatorial coupling (`card_graphDiff_le_of_cert`).
- `AxiomAudit.lean` — Executable `#guard_msgs` axiom-check target for `C3bKakeya.c3b_kakeya_upper_bound`.

## Scope & Limitations

- The Lean proof certifies `C3bKakeya.c3b_kakeya_upper_bound` for all abelian groups `G : Type` and finite graphs $E \subseteq A \times B$ under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The upper bound $C_{3b} \le 414 / 227 \approx 1.823789$ remains above known lower bounds (around $1.77898884$) and does not determine the exact value of $C_{3b}$.
- Comparator verification is configured in `comparator.json`, and `AxiomAudit.lean` checks axiom dependence via `#guard_msgs`.
- This formalization strictly improves the unstarred upper bound $209357544569848128 / 114631769327023765 = 1.8263483657\ldots$ (`[F2026]`, without $2$-torsion) and its all-abelian-groups bound $10304335425987192362 / 5641833174538280329 = 1.8264161855\ldots < 1.82641619$. Tighter unrefereed starred candidates exist on `teorth/optimizationproblems` `constants/3b.md`, notably `[Iqb2026f]` ($122/67 \approx 1.82089552^*$) and `[Eri3b2026]` ($1002539/550576 \approx 1.82089121^* < 1.82089122$).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial 4.0 International).
