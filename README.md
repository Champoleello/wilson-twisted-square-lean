# Low spectrum and spectral gap of the three-dimensional SU(2) Wilson transfer matrix with 't Hooft twist at weak coupling

*A proof on paper for β ≥ n^(4/3+ε) and a proof in Lean for β ≥ C n⁵*

Andrea Lelio Ciampolillo · 1.0.0 · preprint manuscript and Lean 4 code · December 2026

Archived on Zenodo: [doi:10.5281/zenodo.25716251](https://doi.org/10.5281/zenodo.25716251) (all versions). Version 1.0.0 is [10.5281/zenodo.25716252](https://doi.org/10.5281/zenodo.25716252).

[Paper](paper/twisted-square.pdf) ([LaTeX](paper/twisted-square.tex)) · [Citation](CITATION.cff) · [Licenses](NOTICE)

## Result

The model is SU(2) lattice gauge theory with the Wilson action in three dimensions. Space is an n × n periodic square with one unit of 't Hooft magnetic twist, and T is the transfer matrix in the time direction, with eigenvalues λ₀ ≥ λ₁ ≥ … At weak coupling the low spectrum is that of a free field with twisted momenta. For every fixed j, n log(λ₀/λⱼ) → Eⱼ, where the Eⱼ are the sums π Σ |m| r_m over occupation numbers r_m of the points m of ℤ² with at least one odd coordinate. The first excited group has four states at energy π/n, the next is at √2 π/n.

| Theorem | Range | Sides | Status |
|---|---|---|---|
| A | β ≥ n^(4/3+ε), every ε > 0, uniformly in β | n even, large | **on paper only**, read by two AI systems and no expert |
| B | β ≥ C n⁵, C depending on the energy cutoff | every large n | **verified in Lean**, by a different and more elementary proof |

Theorem B is much weaker in β. It does not certify any step of the proof of Theorem A, and Lean says nothing about the exponent 4/3.

**This is not a proof of the Yang–Mills mass gap.** The physical side n/β tends to zero, and the gap π/n is a finite-size effect of the twisted boundary condition. Nothing is shown in the continuum limit, in infinite volume or in dimension four.

## What is new and what is not

- The leading energies are known from perturbation theory ([arXiv:1211.0807](https://arxiv.org/abs/1211.0807), [arXiv:1807.03481](https://arxiv.org/abs/1807.03481)).
- The nearest text we know is the [manuscript of Sussman and Alpöge](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/3932084/YM3/YM3_II.pdf), Theorem AS(9). For sides that are powers of a large odd integer it states bounds on the first energy for all β ≥ n/c₀, which is a much larger range than here, and the same leading values in the limit of small physical side. It is conditional on a hypothesis on Hessians, called (Hess) there, and is described as work in progress.
- [Misumi](https://arxiv.org/abs/2612.00849) treats a four-dimensional model with twist, at a fixed number of sites of the small torus.
- What is proposed here: a proof without the hypothesis (Hess), for all large even sides (Theorem A) or all large sides (Theorem B), for every fixed level with its multiplicity, and the Lean verification of Theorem B.
- We read the statements of these works and did not verify their proofs. We did not find the present statements elsewhere in a search made between 26 and 28 December 2026. This is not a proof of novelty. Section 1.4 of the paper has the full comparison.
- No exponent is claimed to be optimal. The constants are not explicit.

## What is verified in Lean

| Paper | Lean (namespace `P4.Tor`) | File in `P4Uniform/` |
|---|---|---|
| Theorem B (Theorem 1.2) | `spectrum` | `ZSpec.lean` |
| Corollary 1.3 (gap with four states) | `gap` | `ZSpec.lean` |
| The operator exists and has a Hilbert basis of eigenvectors | `exists_tr` | `ZSpec.lean` |
| Asymptotics of the partition function | `Zp_main` | `ZMain.lean` |

There is no `sorry`. These statements depend only on `propext`, `Classical.choice` and `Quot.sound` ([logs/axioms.txt](logs/axioms.txt)). Of the 115 modules, 48 are new (listed in [logs/leanchecker.txt](logs/leanchecker.txt)) and 67 come unchanged from [wilson-open-cube-lean](https://github.com/Champoleello/wilson-open-cube-lean). The new ones were also replayed with `leanchecker`.

Limits of this verification:

- Lean does not certify that the formal statements express the intended mathematics, nor the novelty of the result. The definitions are listed in Appendix B of the paper.
- `spectrum` counts eigenvalues. The limit n log(λ₀/λⱼ) → Eⱼ when β/n⁵ → ∞ follows by a short argument on paper (Section 1.2).
- SU(2) is the group of unit quaternions, and function spaces are real.
- The constants C and N exist and are not computed.

## Build

Lean 4.32.0 and Mathlib at revision `81a5d257`, as pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get   # optional, downloads compiled Mathlib
lake build
lake env lean Axioms.lean
```

With Mathlib already compiled this takes about ten minutes on four cores.

## Numerical checks

The scripts in `checks/` test algebra and exponents of the paper proof of Theorem A. They do not verify the estimates. They need NumPy, and `checks/second-order` also SymPy. Recorded outputs are in the `recorded.txt` files. Comments and outputs are in Italian.

## Use of generative AI and status

AI use in this work is substantial and affects every part of it. The proofs, the Lean code, the scripts and the text were produced with generative AI systems (Astra 6.3 and Claude Opus 5.6) under the author's direction. The argument for Theorem A was produced in a series of notes by both systems, and the part that leads to the exponent 4/3 comes from Astra 6.3. Claude Opus 5.6 checked it and wrote the text, and a separate session of the same model read it once. Agents of Astra 6.2 then read the whole text once and asked for corrections, and one of them checked the corrections. Claude Opus 5.6 wrote and compiled the Lean code. One agent of Astra 6.2 compared the formal definitions and statements with the paper and found that they agree. It did not recompile the code.

The author is an undergraduate physics student at the University of Turin and not a specialist in this field. The author managed the AI systems, directed them where possible, and checked the output by comparing the systems with one another. The AI systems are not authors. The author takes responsibility for the content.

No expert has reviewed the manuscript or the code, and there has been no peer review.

## Related work by the same author

- [The weak-coupling Wilson transfer on growing open SU(2) cubes](https://github.com/Champoleello/wilson-open-cube-lean) ([doi:10.5281/zenodo.25634925](https://doi.org/10.5281/zenodo.25634925)).
- [From Wilson purity to phasewise spectral gaps in Lean](https://github.com/Champoleello/wilson-gap-lean) ([doi:10.5281/zenodo.25632166](https://doi.org/10.5281/zenodo.25632166)).

## Licenses

Software: [Apache-2.0](LICENSE). Manuscript in `paper/`: [CC BY 4.0](paper/LICENSE). See [NOTICE](NOTICE).
