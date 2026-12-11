# Lean notes on the incomplete Fermat kernel

Independent, AI-assisted replication and formalization notes for Goldbach Research's task `L-goldbach-fixed-target-incomplete-fermat-kernel`. **Not a submission, not a proof or refutation of the eventual statement, and not a claim of priority.**

## What is checked

Let `A(N) = floor(N^(2/3))`. For each prime `p` in the closed interval
`[floor(N/3), floor(2N/3)]`, set `m = N - p`. If `m` is squarefree and
`N < minFac(m)^3`, count the integer bases `a` in `[A(N), 2*A(N))` with
`a^(m-1) mod m = 1`. Sum those counts to get `T(N)`. The task asks whether
`81*N^3 < T(N)^2` for every sufficiently large even `N`.

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Failure for all integers `12 <= N <= 10^12` | [`fails_through_one_trillion`](FermatFiniteObstruction.lean) | Unconditional. Uses the interval length and an elementary mod-30 residue count, not enumeration of targets. Any eventual cutoff must be larger. |
| Exact finite decomposition and progression budget | [`frozen_count_matches`](FermatExactFrozen.lean), [`frozen_le_prime_and_analyticBudget`](FermatPackedFibers.lean) | The checked finite upper bound separates genuine prime pairs from a sum over the two-prime complements. |
| Integer-only sufficient certificate | [`passes_of_prime_certificate`](FermatFiniteTail.lean) | Distinct central prime witnesses plus an integer `a` with `a^3 <= N^2` suffice if the certificate's squared threshold passes. Not a list of certified successful targets. |
| Analytic upper bound and pointwise threshold | [`analytic_budget_logarithmic`](FermatLogSaving.lean) | `480*N^(3/2)/log(N)` upper bound on the composite *budget*, with the standard Montgomery–Vaughan prefix statement as an explicit hypothesis. The upstream proof is not bundled or linked in this build. The sufficient fixed positive margin above `9*N^(5/6)` does not need that hypothesis. |
| Weighted counts and exceptional sets | [`exception_bound_of_weighted_moment`](FermatVonMangoldtBridge.lean) | The finite transfer and the prime-power error are checked. A density-one consequence uses a published mean-square theorem as mathematical input; that external theorem and its asymptotic application are not replayed here. |

## Prior work and what this adds

The official [discussion #8822](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8822) preceded these notes. The opening post by **mmjYumengJin** gave the prime-side reduction. **HymnOfLight** reported a much longer failure interval using an explicit prime-counting bound. **yzjdlrj-netizen** reported a stronger normalized error bound, the same density-one implication, and much larger finite failure examples. Those are reports in the discussion, not claims of official acceptance here. The `10^12` bound is a weaker result with a short elementary arithmetic route in an independently checkable Lean package. These notes do not extend the reported cutoff or solve the pointwise lower-bound problem.

Background: classical Fermat-liar counting ([Monier](https://doi.org/10.1016/0304-3975(80)90007-9), [Erdős–Pomerance](https://renyi.hu/~p_erdos/1986-11.pdf)); [Montgomery–Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708); [Coppola–Laporta, On the representation of even integers as a sum of two almost equal primes](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf).

## Reproduce

Install [Elan](https://lean-lang.org/lean4/doc/setup.html) and use the pinned Lean 4.36.0 / Mathlib revision in this repository. On a clean checkout, populate the selected Mathlib cache once:

```sh
lake exe cache get Mathlib.FieldTheory.Finite.Basic Mathlib.Algebra.Polynomial.Roots \
  Mathlib.Order.Interval.Finset.Nat Mathlib.Data.Nat.Squarefree \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Ring Mathlib.Tactic.NormNum \
  Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
  Mathlib.Data.Nat.Factorization.Induction Mathlib.Data.Nat.Totient Mathlib.Data.Nat.Sqrt \
  Mathlib.Algebra.Order.BigOperators.Group.Finset
bash check.sh
```

The script elaborates each file in dependency order and prints axiom audits for selected statements.

## 中文摘要

这是独立复现与 Lean 形式化记录，不是原创性或优先权声明，也不是官方原题投稿。模 30 的初等证明从头核验了 12 到一万亿的完整有限障碍；已有讨论报告过更强的界。原题说的是从某个起点以后对每个偶数都成立，有限范围内的失败不能反驳它。
