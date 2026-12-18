# Growth of Integer Sequences Commuting with $f(n) = (n^2 + n + 4)/2$ (MathOverflow 449289)

Formalized Lean 4 proof and mathematical write-up (English & Chinese) answering [MathOverflow 449289](https://mathoverflow.net/questions/449289) ([Left to Solve `mo-449289`](https://lefttosolve.com/p/mo-449289)).

## Summary of Results

For $f(n) = (n^2 + n + 4)/2$, we study strictly increasing positive integer sequences $g$ satisfying $g(f(n)) = f(g(n))$ and $f(n) + 1 < g(n) < f(f(n)) - 1$ for all $n \ge 1$.

1. **Growth dichotomy with the proposed 8-term prefix** ($5, 9, 17, 29, 47, 73, 109, 155$):
   - Continuum many extensions ($2^{\aleph_0}$) satisfy $g(n) = o(n^3)$ (and $4g(n) \le n^3$ for all $n \ge 17$).
   - Continuum many extensions ($2^{\aleph_0}$) satisfy $\limsup_{n\to\infty} g(n)/n^3 = \infty$.
2. **No solution obeys any power law** (even without fixing the prefix):
   - No solution satisfies $g(n) = \Theta(n^\alpha)$ for any real $\alpha$: for every solution, one of four explicit rational exponents $p/q \in \{41/14,\; 3/1,\; 33/10,\; 27/8\}$ has $g(n)/n^{p/q}$ unbounded above along one orbit and tending to $0$ along another.
3. **No fractional-iterate approximation**:
   - No extension of the proposed prefix is comparable up to fixed positive multiplicative constants to any real function $h > 0$ commuting with $f$ and satisfying $h \circ h = f^{\circ 3}$.

## Files

- [`MO-449289-English.md`](MO-449289-English.md) — Complete English proof and analysis.
- [`MO-449289-证明.md`](MO-449289-证明.md) — Complete Chinese proof and analysis (中文证明).
- [`Growth.lean`](Growth.lean) — Lean 4.33.1 / Mathlib 4.33.1 formalization of `QuadraticGrowth.growth_dichotomy`, `QuadraticGrowth.oscillation`, and `QuadraticGrowth.universal`.
- [`Audit.lean`](Audit.lean) — Axiom verification script.

## Lean Verification

Built and checked with Lean `v4.33.1` and Mathlib `v4.33.1`:

```text
'QuadraticGrowth.growth_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuadraticGrowth.oscillation' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuadraticGrowth.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no custom axioms, and no `native_decide`.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
