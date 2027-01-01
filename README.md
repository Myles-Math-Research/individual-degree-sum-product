# Sum-Product Growth from Individual Degree Bounds

[简体中文](README.zh.md)

Research draft v1.0.0 of 31 December 2026 · [Paper](manuscript/paper.pdf) · [TeX](manuscript/paper.tex) · [Targets](lean/Targets.lean) · [Lean entry points](lean/Check.lean)

Take the square roots of many different primes. Each one satisfies a quadratic equation, yet putting them all in a single field can require exponential degree. Can this freedom keep both the sums and the products small? The answer is no. We prove near-maximal growth at every fixed number of terms, even when the elements come from different number fields.

There is a converse for real counterexamples. Some arbitrarily large sets of $N$ reals have at most $N^{1.9}$ sums and at most $N^{1.9}$ products. We show that any such set can contain at most $N^{0.9+o(1)}$ elements of degree at most $d$ for each fixed $d$. We construct examples with at least $N^{0.9}/8$ integers using a known real example as input.

The key step transfers the three-set theorem of Alpöge, Anonymous and Claude from a common field to one individually restricted set with two unrestricted partners. [Bourgain and Chang](https://doi.org/10.1007/s11854-009-0033-0) treated individual degrees under a small-product hypothesis and also obtained large growth at a fold chosen in terms of the requested power. Here the number of terms is prescribed.

## Main estimate

In a characteristic-zero field let $A$ have $N$ elements and let $X$ be any subset whose elements each have degree at most $d$ over the rationals. For fixed $d\ge 1$, $h\ge 2$ and $\varepsilon>0$, the paper proves for all sufficiently large $N$ that

$$
\max\{|hA|, |A^{(h)}|\} \ge N^{1-\varepsilon}|X|^{h-1}.
$$

Both operations allow repetitions. The other elements of $A$ may be transcendental. In the three-set theorem only the set shared by the sum and the product needs the individual degree bound. There is no height condition.

If both outputs have size at most $N^{h-\delta}$, the resulting exponent for $|X|$ is $1-\delta/(h-1)+o(1)$. The examples match the exponent up to $o(1)$ for $0<\delta<0.101031$ at $h=2$ and $0<\delta<0.101031(h-1)/2$ at $h\ge 3$. The paper also gives a sufficient varying degree at the scale of nine iterated binary logarithms. Its optimal scale is unknown here.

## What the Lean proofs verify

These are theorems with explicit inputs. The sources use Lean 4.33.1 and the module namespace `IDSP`. They prove the reductions, the new bounds and the transfer of sharpness. They do not build the major external theorems. A clean axiom report for an implication still leaves its hypotheses to be supplied.

| Paper result | Entry in the code | Input |
|---|---|---|
| 1, 2 and 3 | `checked`, `two`, `many`, `three`, `joint`, `few` | [Common](lean/Targets.lean), or either explicit version through [Input](lean/Input.lean) |
| 4 | `AAC`, `Sernau`, `fromAAC`, `fromSernau` | External results, only the conversion of thresholds is proved here |
| 5 | [localize](lean/Localize.lean), [partners](lean/Partners.lean) | An image-size failure and collision closure |
| 6–8 | [extract](lean/Extract.lean), [fix_sum and fix_prod](lean/Rigidity.lean), [unique_sum and project_prod](lean/Projection.lean) | Finite group and field hypotheses |
| 9 | [count](lean/Count.lean), [descent](lean/Transfer.lean), [threeAt_of_field](lean/Three.lean) | Two common-field estimates and numerical conditions |
| 10 | [sharpness](lean/Sharp.lean), [fromYu](lean/Examples.lean) | Arbitrarily large real examples with a fixed saving |
| 11 | [varying, growing, growingJoint, growingFew](lean/Uniform.lean) | Theorem 4 or Sernau's result via `aacOfSernau` |

Take $k=h-1$ in [Growth](lean/Growth.lean) and [Applications](lean/Applications.lean), and $k=h-2$ in [Mix](lean/Mix.lean) and [Sharp](lean/Sharp.lean). The sharpness statement uses $s=\delta/(h-1)$. The Lean lower count concerns elements of degree at most one. The construction chooses natural numbers. The numerical illustration and the comparison with the logarithmic-degree examples in the paper are deductions on paper. Lean quantifies over fields in `Type`.

## Sources of the inputs

* The three-set conclusion of [Alpöge, Anonymous and Claude](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/statements/ErdosSzemeredi.lean) is an input. See its [proof entry](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/03-effective-mordell-skolem-ridout/src/Statements/ErdosSzemerediProved.lean) and [Sutherland's check for statement 19](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html#ErdosSzemerediProved). The standalone statement file is a challenge.
* [Sernau's version](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SumProduct.lean) has a smaller threshold. It is a rewriting of the same work. See [the verification record](https://math.mit.edu/~drew/abc-lean/).
* [Bloom, Sawin, Schildkraut and Zhelezov](https://arxiv.org/abs/2605.28781v1) supply a qualitative power saving. The concrete range uses the second conjunct of [Yu's theorem](https://github.com/spiderduckpig/real-sum-product-1898969/blob/eb2089e0feb21988d1a6eda163854896fd91997d/Solution.lean#L26-L31). See [the Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000105-v1.json).

## Reproduction

Use Linux or WSL, Git and Python 3.10 or newer. The checker takes a local Mathlib checkout. Use Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with the dependency versions in [the list](lean/dependencies.txt). The location of this source tree may contain spaces.

From the unpacked root, verify the archive manifest with `sha256sum -c SHA256SUMS`. In a configured Mathlib checkout with compiled dependencies, run the following with the two directories set appropriately.

~~~bash
project="$PWD"
cd "$MATHLIB"
lake env python3 -Bu "$project/lean/verify.py" --mathlib "$PWD" --fresh
~~~

If starting with an unbuilt pinned Mathlib checkout, obtain its matching build cache first, for example with `lake exe cache get`. A preconfigured Lean environment with the same compiled dependencies on `LEAN_PATH` can invoke `python3 -Bu "$project/lean/verify.py" --mathlib "$MATHLIB" --fresh` directly. The script itself never fetches dependencies. It checks the Lean version, Mathlib revision and target hash. It does not authenticate the compiler or the compiled dependencies.

All 19 project modules are compiled in order with a new empty output directory. The script checks the 31 named axiom reports, expects the two-term theorem to be rejected at the many-term type, and replays each module using Lean's own kernel. The intentional type mismatch should be followed by a pass message. The optional `--fresh` additionally replays the entire import closure from an empty environment. This uses the same kernel implementation. A successful run ends with a pass line and exits with code zero.

For the PDF see [the build instructions](manuscript/BUILD.md). Obtain the pinned, unmodified JMLR style separately as described there. Use `SOURCE_DATE_EPOCH=1798675200` for the dated build. The script checks the style digest. Cross-platform comparison should inspect visible content and link targets as well as metadata.

## Attribution and terms

The individual-degree question and an initial approach arose in a user-directed AI research discussion. OpenAI Codex developed the argument, wrote the proofs and manuscript, and performed local verification. Independent human review is outstanding. No journal submission or endorsement is implied.

* Original Lean proof and verification code are offered under the [MIT license](LICENSE). The manuscript build utilities and blank starter have [their own MIT notice](manuscript/STYLE-LICENSE).
* Original prose, TeX manuscript and PDF are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) to the extent rights are available. Attribute by the title and version above, include the [source link](https://github.com/Myles-Math-Research/individual-degree-sum-product) and license link when sharing, and identify changes.
* Third-party material keeps its own terms. For upstream statements recast as inputs, see [attributions](NOTICE.txt) and [Apache 2.0](Apache-2.0.txt). Lean, Mathlib, the external proof repositories and the official JMLR style are not redistributed in this archive.
