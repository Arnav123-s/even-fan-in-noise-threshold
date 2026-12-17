# Sharp noise thresholds for Boolean formulas of even fan-in

[Verification runs](https://github.com/Arnav123-s/even-fan-in-noise-threshold/actions/workflows/verify.yml) · [Version 1.0.0](https://github.com/Arnav123-s/even-fan-in-noise-threshold/releases/tag/v1.0.0) · [Cite the proof](CITATION.cff)

[**Read the theorem**](AllEven.lean#L4324-L4338) · [Model](AllEven.lean#L303-L315) · [Independence](AllEven.lean#L383-L406) · [Build](#check-the-proof)

For every even fan-in $n=2m\ge 4$, there is a sharp threshold $\beta_n$ for independent gate errors. With a common flip probability $0\le e\le 1/2$, **reliable computation is possible exactly when $e<\beta_n$**. Equality already rules it out.

Reliable computation means there is one positive margin $\eta$ that works for all input sizes. For each Boolean function on finitely many bits there must be a formula whose probability of giving the correct answer exceeds $1/2+\eta$ on **every** assignment. The formula can depend on the function and the error rate.

## Where the threshold comes from

Let $M(x)$ be the probability that strictly more than half of $n$ independent bits of mean $x$ are one. Set $D(x)=M'(x)$. The proof gives a unique solution $p$ in the interval below and the resulting critical error.

$$
(p-1/2)D(p)+M(p)=1/2,\qquad 1/2<p<1/2+1/(4n).
$$

$$
\beta_n=\frac{1-1/D(p)}{2}.
$$

Ties shift an even vote away from the fair input distribution. At the critical noise, the inverted strict vote has a fixed point at $p$ and slope $-1$ there. The main difficulty is to rule out better performance by **arbitrary truth tables with unequal input probabilities**. The proof bounds their effect on a change in signal, then shows that a fixed positive separation at or above the threshold permits only a bounded number of relevant variables.

## What the formula model allows

- Each internal vertex applies any Boolean table on $n$ bits. It may ignore pins.
- Leaves read exact input bits or constants. The same input label can occur many times.
- Every gate occurrence has an independent output flip. Two copies of a subtree read the same assignment and have separate faults.
- The root bit is the answer. Circuits that reuse a noisy intermediate output are outside the theorem.

## Proof structure

~~~mermaid
flowchart TD
    A["Displaced fixed point of the inverted vote"] --> B["Restore a signal below threshold"]
    A --> C["Choose a weighted probability scale"]
    C --> D["Pair averaging bounds arbitrary tables"]
    D --> E["Finite loss bounds relevant inputs"]
    B --> F["Exact threshold for every even fan-in ≥ 4"]
    E --> F
~~~

The two branches prove the two implications. The lower bound constructs a formula. The upper bound also excludes reliability at equality.

## Reading the proof

Everything is in one Lean module. Start at [§49, the conclusion](AllEven.lean#L4324), then follow whichever implication you want to check.

| Question | Lean source |
| --- | --- |
| How are probabilities related to explicit fault masks? | [Tree](AllEven.lean#L303) · [World](AllEven.lean#L383) · [fault_law](AllEven.lean#L456) |
| Which quantifiers are uniform in input size? | [uniform and bounded](AllEven.lean#L511-L520) |
| How are the critical point and error defined? | [M, D, K and beta](AllEven.lean#L3885-L3891) · [Root](AllEven.lean#L4286) |
| How does the argument cover every table? | [Pair averaging](AllEven.lean#L2468) · [Support](AllEven.lean#L2860) · [All gates](AllEven.lean#L3119) |
| Why does reliability fail at equality? | [Strict loss](AllEven.lean#L3339) · [Uniform loss](AllEven.lean#L3458) · [Upper bound](AllEven.lean#L3580) |
| How is a formula constructed below threshold? | [Restoration](AllEven.lean#L4113) · [Amplification](AllEven.lean#L4179) · [Lower bound](AllEven.lean#L4252) |

## Check the proof

Install [Elan](https://lean-lang.org/install/) and Git. From a terminal, run

~~~sh
git clone --branch v1.0.0 --depth 1 https://github.com/Arnav123-s/even-fan-in-noise-threshold.git
cd even-fan-in-noise-threshold
lake update
lake exe cache get
lake build AllEven
~~~

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [Lake configuration](lakefile.toml) pins Mathlib by commit. The first build needs network access for dependencies. Elaboration of the proof can take several minutes.

## Independent verification on Linux

In a fresh clone after the Mathlib setup above, use Bash and Python 3.11 or later. The following commands check the release inventory, elaborate the source directly and audit the [54 reports](AllEven.lean#L4342). A source hash or a saved transcript alone cannot verify the mathematics.

~~~sh
set -euo pipefail
sha256sum --check --strict SHA256SUMS
lake env lean -j 1 -s 65536 AllEven.lean | tee ../all-even.log
python3 -B check_axioms.py ../all-even.log
~~~

Success prints **PASS. All 54 declarations use only the permitted axioms.** The main declaration is `Noisy.All.all_even_threshold`. The expected axiom set is limited to `propext`, `Classical.choice` and `Quot.sound`.

## Scope and provenance

[Yang, p. 6](https://arxiv.org/pdf/2408.08239#page=6) gives the motivating question. The Lean result applies under the conventions above. Assessment of historical priority and correspondence to other formulations is open to review.

Arnav Sinha · [Apache License 2.0](LICENSE) · [Provenance and OpenAI Codex assistance](NOTICE)
