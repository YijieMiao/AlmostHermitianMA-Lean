# Sharp Dini estimates for the complex Monge–Ampère equation on compact almost Hermitian manifolds

## Paper versions

| Version | Paper | Lean 4 source | Verification |
| --- | --- | --- | --- |
| Original Hölder estimates (67 pages) | [arXiv:2612.22672v1](https://arxiv.org/abs/2612.22672v1) | [Tagged source](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/arxiv-2612.22672-v1) (`fef60f4`) | [Proof guide](https://github.com/YijieMiao/AlmostHermitianMA-Lean/blob/arxiv-2612.22672-v1/VERIFICATION.md) · [64 supplementary checks](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/arxiv-2612.22672-v1/SectionChecks) |
| Sharp Dini estimates (62 pages) | [Current manuscript (PDF)](ma_dini_8.pdf) | [Main statements](Paper/Numbered.lean) (`main`) | [Proof guide](VERIFICATION.md) |

**Original paper.** In *A purely elliptic approach to global $C^{2,\alpha}$ estimates for the complex Monge–Ampère equation on compact almost Hermitian manifolds*, Theorem 1.1 gives the global Hölder estimate without an a priori Laplacian bound. For a log density with modulus $\Omega$, Theorem 1.2 gives a gradient bound if $\Omega$ is Dini and a real Hessian bound if $\sqrt{\Omega}$ is Dini. With a prescribed complex trace bound, Theorem 1.3 needs only the Dini condition on $\Omega$ for the Hessian estimate and proves sharpness on the flat torus for concave moduli.

**Current manuscript.** Theorem 1.1 proves the real Hessian estimate under the Dini condition on $\Omega$ alone, without an a priori complex trace bound. For continuous concave moduli, Theorem 1.2 proves necessity on each fixed almost Hermitian background in complex dimension at least two. The Hölder estimate now appears as Corollary 1.4 and the prescribed trace result as Theorem 1.5.

The results and build instructions below refer to `main`. To reproduce the original paper's checks, follow the [instructions at the tagged commit](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/arxiv-2612.22672-v1#readme).

## Current Lean project

[Paper.lean](Paper.lean) imports the proof libraries. [Numbered.lean](Paper/Numbered.lean) gives the statements of the main results in the order of the paper. The source uses Lean 4.36.0, the Mathlib revision in [lakefile.toml](lakefile.toml) and the bundled [TauCeti](vendor/README.md) sources.

## Main results

* [Theorem 1.1](Paper/Numbered.lean) gives classical existence, uniqueness, the real Hessian and complex trace estimates, uniform equivalence of the forms and a common modulus for the coordinate Hessians. The integral of the modulus divided by the radius is finite. There is no trace bound in the hypotheses.
* [Theorem 1.2](Paper/Numbered.lean) proves sharpness on each fixed background in complex dimension at least two. For a continuous concave modulus the Dini condition is equivalent to each of three assertions. For a non-Dini modulus a single sequence gives divergence at the prescribed point, a uniform first derivative bound and a limiting datum with no classical solution.
* [Corollary 1.4 and Theorem 1.5](Paper/Numbered.lean) concern Hölder data and the prescribed trace problem, including the criterion on the flat torus.
* [Corollary 7.3](Paper/Section73.lean) identifies the bounded Kähler solution. The proof obtains [local potentials](Paper/LocalPotential.lean) from holomorphic coordinates and the closed positive form, and identifies [the local recursive product](Paper/BTDefinition.lean) with the measure obtained by decreasing approximation.

[The proof guide](VERIFICATION.md) lists the results in all eight sections. The current numbering is the one in this guide and in the declarations under MAKH.Numbered. Some names in the underlying libraries are retained for compatibility.

## Verification of the 62-page manuscript

The [proof guide](VERIFICATION.md) maps all 16 numbered results to Lean declarations and explains where the formal arguments differ from the text. The current revision includes the [dyadic estimates](Paper/DyadicBounds.lean), the [spectral cutoff in Section 4.4](Paper/SpectralCutoff.lean), the [gradient bound independent of the modulus](Paper/TraceOnlyGradient.lean), and the [Kähler volume normalization](Paper/GeometricMean.lean). A [separate test](Tests/OrdinaryDiniViscosity.lean) checks Corollary 7.2 under the ordinary Dini condition.

The build and tests passed with warnings treated as errors. Kernel replay covered all 11,586 declaration entries in the 1,138 modules of the four project libraries. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The tests and external dependencies are counted separately.

## Reproduction

With elan, Git, Python 3.9 or later and shasum installed, run the following commands from the directory containing lakefile.toml. The first command downloads the Mathlib cache and can be omitted if it is already available.

```sh
lake exe cache get
sh validation/run.sh
python3 validation/vendor.py
```

[The verification script](validation/run.sh) builds the libraries and tests with warnings treated as errors. It prints the [selected statements](validation/Statements.lean), checks their dependencies and replays the project declarations in the Lean kernel. The outputs go to audit/edition. The separate check of the bundled dependency writes to audit/.
