# Lean proof guide

The table follows the eight sections of the 62-page manuscript. Each row names a declaration or group of declarations to inspect. The common namespace prefix MAKH is omitted. [Statements.lean](validation/Statements.lean) prints the types, runs `assert_no_sorry` and prints the axiom dependencies. A short name in an older source file can have a different number from the corresponding result in this table.

| Result | Lean declaration and scope |
| --- | --- |
| Theorem 1.1 | [Numbered.theorem_1_1](Paper/Numbered.lean). The choice of constant precedes the datum. The modulus on a compact chart set is independent of the solution. |
| Theorem 1.2 | [Numbered.theorem_1_2](Paper/Numbered.lean). The three equivalences and the sequence at any prescribed centre appear in one statement. The final clause excludes a classical solution for every additive constant, with no normalization imposed on the candidate. The proof uses [normalization by translation](MAKH/CTWLowerNormalize.lean). |
| Corollary 1.4 | [Numbered.corollary_1_4](Paper/Numbered.lean). The finite coordinate cover is chosen before the Hölder exponent and the data bound. |
| Theorem 1.5 | [Numbered.theorem_1_5_forward, theorem_1_5_iff and theorem_1_5_nonDini](Paper/Numbered.lean). These include the reverse trace estimate and the fixed cap above the complex dimension. |
| Lemma 2.1 | [Abp.estimate_2_3_riemannian](MAKH/SectionTwoVolume.lean) gives the exponent 2n+1 with the Riemannian volume. [Abp.lemma_2_1](MAKH/AbpTheorem.lean) supplies the common modulus of the normalized potentials. See also the [compactness argument](MAKH/SectionTwoCompact.lean). |
| Lemma 2.2 | [AB.Front.simultaneous_approximation](Paper/Front.lean). The regularizations use the same sequence. |
| Proposition 3.1 | [AB.Front.smooth_apriori](Paper/Front.lean). The comparison and auxiliary equations are proved in the project. |
| Lemma 4.1 | [AB.Front.log_lower_support_real_exponent](Paper/ExactLargest.lean) and [regularity on a ball](Paper/ExactSmooth.lean). The argument uses a corrected Rayleigh quotient. |
| Lemma 4.2 | [AB.Auxiliary.finite_weighted_eigenvalue_from_geometry](Paper/ExactMixtures.lean) allows arbitrary finite convex combinations. See also the [gradient calculation](Paper/ExactRows.lean). |
| Lemma 6.1 | [TraceForward.frozen_operator_on_manifold](Paper/ExactTrace.lean) and [Frozen.op_lipschitz_symmetric](Paper/ExactFrozen.lean) cover the operator and the perturbation bound in local coordinates. The gradient estimate comes from [gradient_of_prescribed_trace](Paper/TraceOnlyGradient.lean). The constants in the freezing estimate are chosen before the modulus, without a Dini assumption. |
| Lemma 6.2 | [Numbered.theorem_1_5_forward](Paper/Numbered.lean) includes the common chart modulus and the geometric converse. |
| Proposition 6.3 | [Flat.torus_controlled_operator](MAKH/TorusOperator.lean) and [Numbered.theorem_1_5_nonDini](Paper/Numbered.lean) give smooth examples with two-sided form bounds and unbounded real Hessians. |
| Corollary 6.4 | [Numbered.theorem_1_5_iff](Paper/Numbered.lean) gives both directions in operator norm. |
| Lemma 7.1 | [AH.solution_unique](MAKH/AlmostUnique.lean) and [the segment calculation](Paper/Segment.lean) give classical uniqueness and the linearization. |
| Corollary 7.2 | [Numbered.theorem_1_1](Paper/Numbered.lean) identifies continuous viscosity solutions for ordinary Dini data. The [test of the corollary](Tests/OrdinaryDiniViscosity.lean) derives the data bound by compactness and checks both directions and uniqueness. See [AH.viscosity_iff_touch](MAKH/ViscTouch.lean) for the test convention and Numbered.corollary_1_4 for the Hölder estimate. |
| Corollary 7.3 | [PaperOne.corollary_7_3, corollary_7_3_holder and corollary_7_3_holder_mean](Paper/Section73.lean) use the normalized integral of the density. For the mean normalization [corollary_7_3_geometric_mean](Paper/GeometricMean.lean) constructs the regular probability measure of the normalized top form. Both integrals use this same measure. |

## Proofs and their scope

* The [dyadic bounds in the introduction](Paper/DyadicBounds.lean) include both factors of log 2. Equivalence of integrability and summability covers divergence separately, since Lean assigns default values to a nonintegrable real integral and a nonsummable real series.
* The unnumbered gradient lemma in Section 4.2 uses [gradient_inequality_in_columns](Paper/ExactRows.lean). A diagonal unitary frame is constructed, and the real orthonormal basis is arbitrary.
* The [spectral interval calculation in Section 4.4](Paper/SpectralCutoff.lean) proves the smooth extension, its agreement near the compact interval, concavity and ellipticity on the interval, and the two variations. The [formal proof of closedness](DiniEndpoint/ABAUXClosed.lean) proceeds by compactness and regularity, independently of that calculation.
* In Section 6.1 the proof by reflection gives the gradient bound with precisely the dependence on geometry, the data bound and the trace cap used by the linear estimate in the text. The original Section 6.2 proof of the Hessian estimate also uses a two-point gradient bound under the Dini hypothesis of Theorem 1.5(i). Both arguments are independent of Proposition 3.1.

[Section 7.4](Paper/MeanProduct.lean) also includes the radial regularization in standard complex coordinates, with the [flux formula](Paper/MeanFlux.lean), monotonicity, local convergence through order two and identification of the limiting measure.

The comparison in Section 5 enters Proposition 3.1 through AB.Auxiliary.graph_bounds and the estimates for successive solutions. The [geometric calculations](Geometry.lean) include curvature commutators, the Jacobi equations and derivatives of the almost complex structure. The [weak Hessian limit](Paper/WeakLimit.lean) gives a separate verification by integration by parts. Section 8 supplies the counterexamples in Theorem 1.2, the [derivatives of the cutoffs](Paper/CutoffJets.lean), [convergence and divergence at a given point](Paper/EffectiveC1.lean), and the [criterion for general upper moduli](Paper/Effective.lean).

The Lean proofs sometimes use a different argument for the same assertion. Examples include the choice of a lower support in Section 4, estimates in a local unitary frame in Section 5, and uniqueness for the particular measure in Section 7. The smooth theory also uses estimates for a single potential. In Section 7.4 integrability is expressed by the availability of holomorphic coordinate charts. The local product is defined recursively on coefficient measures in a fixed frame. The comparison with smooth decreasing approximations is proved for the locally bounded potentials used here. This scope does not include a general theory of currents or a proof of the Newlander–Nirenberg theorem.

## Checks

The [inventory](validation/Inventory.lean) includes private and generated declarations. [Kernel replay](validation/Replay.lean) starts with the external dependencies loaded and rechecks the four project libraries in dependency order. The transgression for the mass formula and the local product both use the natural number recursor. Every module entry must be accounted for, including private declarations and generated lemmas. A partial or unsafe entry stops the check. [Proof paths](validation/paths.py) follow references in proof terms for the main results, the auxiliary equations and the separate local calculations. The audit checks that the Section 6.1 freezing estimate uses the trace-only gradient lemma and that neither it nor Theorem 1.5(i) uses the smooth estimate of Proposition 3.1. Auxiliary calculations can also have independent proofs outside these paths.

The kernel checks formal statements. Relating those statements to the mathematical text involves a separate reading of the hypotheses, conventions and conclusions. Neither numerical code coverage nor a successful build by itself checks every displayed line of prose.


The optional [manuscript check](validation/manuscript.py) reads the local TeX file and its matching AUX file after the Lean audit. Run `python3 validation/manuscript.py path/to/paper.tex path/to/paper.aux` to match labels and page numbers to the checked declarations. Its result is `audit/edition/manuscript.tsv`. The table records an editorial correspondence and the script verifies names, numbering and Lean check records.
