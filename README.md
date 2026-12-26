# Ben Green's Open Problem 44 (`less_than_sqrt` Variant) in Lean 4

Formalization of `Green44.green_44.variants.less_than_sqrt` from `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/44.lean`) in Lean 4.36.0.

## Statement

Given $N \in \mathbb{N}$, 1000 strictly increasing primes $p_0 < p_1 < \dots < p_{999}$ satisfying $p_{999}^2 < N$, and subsets $A_i \subseteq \mathbb{Z}/p_i\mathbb{Z}$ with $|A_i| = \lfloor p_i / 2 \rfloor$, let
$$S = \{x \in \{1, \dots, N\} : \forall i \in \{0, \dots, 999\},\; x \bmod p_i \notin A_i\}.$$
Then $10 |S| \le N$.

## Proof Overview

The proof in `Solution.lean` is self-contained and uses Gallagher's Sobolev form of the large sieve:

1. **Local prime lower bound (`local_prime_lower`)**: For each prime $q = p_i$ and exponential sum $f(t) = \sum_{n \in S} e^{2\pi i n t}$, discrete Parseval and Cauchy–Schwarz on the complement $B = (\mathbb{Z}/q\mathbb{Z}) \setminus A_i$ give
   $$\sum_{a=1}^{q-1} |f(a/q)|^2 \ge \frac{q - |B|}{|B|} |S|^2 \ge \frac{1}{2} |S|^2.$$
   Summing over all 1000 primes gives $\sum_{i} \sum_{a=1}^{p_i-1} |f(a/p_i)|^2 \ge 500 |S|^2$.
2. **Well-spaced Farey points**: The fractions $a/p_i$ ($0 \le i < 1000$, $1 \le a < p_i$) are pairwise distinct and $\delta$-separated with $\delta = 1/p_{999}^2$, with every interval $[x - \delta/2, x + \delta/2]$ contained in $[0, 1]$.
3. **Gallagher–Sobolev inequality (`sobolev_point`) + AM–GM + Parseval (`parseval_trig`)**: Choosing $M = 2\pi N$,
   $$500 |S|^2 \le \left(\frac{1}{\delta} + 2M\right)|S| < (N + 4\pi N)|S| < 14 N |S|,$$
   which yields $10 |S| \le N$.

## Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only
- Build: `lake build Challenge Solution`

## Author

洪浩淼 (Hong Haomiao) (`dumbjack`)

## License

Apache-2.0

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.
