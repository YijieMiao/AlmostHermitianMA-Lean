# Lean proof guide

The table follows the numbering of the eight sections. Each row names a declaration or group of declarations to inspect. The common namespace prefix MAKH is omitted. [Statements.lean](validation/Statements.lean) prints the types, runs `assert_no_sorry` and prints the axiom dependencies. A short name in an older source file can have a different number from the corresponding result in this table.

| Result | Lean declaration and scope |
| --- | --- |
| Theorem 1.1 | [Numbered.theorem_1_1](Paper/Numbered.lean). The choice of constant precedes the datum. The modulus on a compact chart set is independent of the solution. |
| Theorem 1.2 | [Numbered.theorem_1_2](Paper/Numbered.lean). The three equivalences and the sequence for an arbitrary prescribed centre appear in the same statement. |
| Corollary 1.4 | [Numbered.corollary_1_4](Paper/Numbered.lean). The finite coordinate cover is chosen before the Hölder exponent and the data bound. |
| Theorem 1.5 | [Numbered.theorem_1_5_forward, theorem_1_5_iff and theorem_1_5_nonDini](Paper/Numbered.lean). These include the reverse trace estimate and the fixed cap above the complex dimension. |
| Lemma 2.1 | [Abp.estimate_2_3_riemannian](MAKH/SectionTwoVolume.lean) gives the exponent 2n+1 with the Riemannian volume. The [compactness argument](Paper/Front.lean) uses the common modulus of normalized potentials. |
| Lemma 2.2 | [AB.Front.simultaneous_approximation](Paper/Front.lean). The regularizations use the same sequence. |
| Proposition 3.1 | [AB.Front.smooth_apriori](Paper/Front.lean). The comparison and auxiliary equations are proved in the project. |
| Lemma 4.1 | [AB.Front.log_lower_support_real_exponent](Paper/ExactLargest.lean) and [regularity on a ball](Paper/ExactSmooth.lean). The argument uses a corrected Rayleigh quotient. |
| Lemma 4.2 | [AB.Auxiliary.finite_weighted_eigenvalue_from_geometry](Paper/ExactMixtures.lean) allows arbitrary finite convex combinations. See also the [gradient calculation](Paper/ExactRows.lean). |
| Lemma 6.1 | [TraceForward.frozen_operator_on_manifold](Paper/ExactTrace.lean) and [Frozen.op_lipschitz_symmetric](Paper/ExactFrozen.lean) cover the operator and the perturbation bound in local coordinates. |
| Lemma 6.2 | [Numbered.theorem_1_5_forward](Paper/Numbered.lean) includes the common chart modulus and the geometric converse. |
| Proposition 6.3 | [Flat.torus_controlled_operator](MAKH/TorusOperator.lean) and [Numbered.theorem_1_5_nonDini](Paper/Numbered.lean) give smooth examples with two-sided form bounds and unbounded real Hessians. |
| Corollary 6.4 | [Numbered.theorem_1_5_iff](Paper/Numbered.lean) gives both directions in operator norm. |
| Lemma 7.1 | [AH.solution_unique](MAKH/AlmostUnique.lean) and [the segment calculation](Paper/Segment.lean) give classical uniqueness and the linearization. |
| Corollary 7.2 | [AH.viscosity_iff_touch](MAKH/ViscTouch.lean) and AH.viscosity_iff_solution_of_exists identify the continuous viscosity solution. |
| Corollary 7.3 | [PaperOne.corollary_7_3, corollary_7_3_holder and corollary_7_3_holder_mean](Paper/Section73.lean) use the normalized integral of the density. The two Hölder estimates cover supremum and mean normalization. |

## Proofs and their scope

[Section 7.4](Paper/MeanProduct.lean) also includes the radial regularization in standard complex coordinates, with the [flux formula](Paper/MeanFlux.lean), monotonicity, local convergence through order two and identification of the limiting measure.

The comparison in Section 5 enters Proposition 3.1 through AB.Auxiliary.graph_bounds and the estimates for successive solutions. The [geometric calculations](Geometry.lean) include curvature commutators, the Jacobi equations and derivatives of the almost complex structure. The [weak Hessian limit](Paper/WeakLimit.lean) gives a separate verification by integration by parts. Section 8 supplies the counterexamples in Theorem 1.2, the [derivatives of the cutoffs](Paper/CutoffJets.lean), [convergence and divergence at a given point](Paper/EffectiveC1.lean), and the [criterion for general upper moduli](Paper/Effective.lean).

The Lean proofs sometimes use a different argument for the same assertion. Examples include the choice of a lower support in Section 4, estimates in a local unitary frame in Section 5, and uniqueness for the particular measure in Section 7. The smooth theory also uses estimates for a single potential. In Section 7.4 integrability is expressed by the availability of holomorphic coordinate charts. The local product is defined recursively on coefficient measures in a fixed frame. The comparison with smooth decreasing approximations is proved for the locally bounded potentials used here. This scope does not include a general theory of currents or a proof of the Newlander–Nirenberg theorem.

## Checks

The [inventory](validation/Inventory.lean) includes private and generated declarations. [Kernel replay](validation/Replay.lean) starts with the external dependencies loaded and rechecks the four project libraries in dependency order. The transgression for the mass formula and the local product both use the natural number recursor. Every module entry must be accounted for, including private declarations and generated lemmas. A partial or unsafe entry stops the check. [Proof paths](validation/paths.py) follow references in proof terms from Theorems 1.1 and 1.2 and Corollary 7.3. Auxiliary calculations can also have independent proofs outside these paths.

The kernel checks formal statements. Relating those statements to the mathematical text involves a separate reading of the hypotheses, conventions and conclusions. Neither numerical code coverage nor a successful build by itself checks every displayed line of prose.
