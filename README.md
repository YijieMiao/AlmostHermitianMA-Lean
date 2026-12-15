# Sharp Dini estimates for the complex Monge–Ampère equation on compact almost Hermitian manifolds

[Read the paper (PDF)](ma_dini_8.pdf) · [Browse the main statements](Paper/Numbered.lean)

[Paper.lean](Paper.lean) imports the proof libraries. [Numbered.lean](Paper/Numbered.lean) gives the statements of the main results in the order of the paper. The source uses Lean 4.36.0, the Mathlib revision in [lakefile.toml](lakefile.toml) and the bundled [TauCeti](vendor/README.md) sources.

## Main results

* [Theorem 1.1](Paper/Numbered.lean) gives classical existence, uniqueness, the real Hessian and complex trace estimates, uniform equivalence of the forms and a common modulus for the coordinate Hessians. The integral of the modulus divided by the radius is finite. There is no trace bound in the hypotheses.
* [Theorem 1.2](Paper/Numbered.lean) proves sharpness on each fixed background in complex dimension at least two. For a continuous concave modulus the Dini condition is equivalent to each of three assertions. For a non-Dini modulus a single sequence gives divergence at the prescribed point, a uniform first derivative bound and a limiting datum with no classical solution.
* [Corollary 1.4 and Theorem 1.5](Paper/Numbered.lean) concern Hölder data and the prescribed trace problem, including the criterion on the flat torus.
* [Corollary 7.3](Paper/Section73.lean) identifies the bounded Kähler solution. The proof obtains [local potentials](Paper/LocalPotential.lean) from holomorphic coordinates and the closed positive form, and identifies [the local recursive product](Paper/BTDefinition.lean) with the measure obtained by decreasing approximation.

[The proof guide](VERIFICATION.md) lists the results in all eight sections. The current numbering is the one in this guide and in the declarations under MAKH.Numbered. Some names in the underlying libraries are retained for compatibility.

## Reproduction

With elan, Git, Python 3.9 or later and shasum installed, run the following commands from the directory containing lakefile.toml. The first command downloads the Mathlib cache and can be omitted if it is already available.

```sh
lake exe cache get
sh validation/run.sh
python3 validation/vendor.py
```

[The verification script](validation/run.sh) builds the libraries and tests with warnings treated as errors. It prints the [selected statements](validation/Statements.lean), checks their dependencies and replays the project declarations in the Lean kernel. The outputs go to audit/edition. The separate check of the bundled dependency writes to audit/.
