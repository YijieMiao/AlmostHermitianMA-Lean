module

public import MAKH.OrbitTransportCarried

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {φ F : M → ℝ} {b : ℝ}

/- Jointly continuous evaluation of the pulled-back form on the frame.
No local choice of eigenbases of the varying matrix is necessary. -/
omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [FiniteDimensional ℝ E] in
theorem frame_matrix_cont (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) {s : Set ℝ} (y : ℝ → M)
    (R : ∀ z, E → TangentSpace I₀ (y z))
    (hc : ∀ X, ContinuousOn (fun z => (⟨y z,R z X⟩ : TangentBundle I₀ M)) s)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (Y : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ z ∈ s, ∀ i j, Y z i j =
      let B := potentialForm φ (inFrame J) (atCenter ωg) (y z)
      (⟨B (R z (e (.inl i))) (R z (e (.inr j))),
        B (R z (e (.inl i))) (R z (e (.inl j)))⟩ : ℂ)) :
    ContinuousOn Y s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_matrix
  intro i j
  have hb (X W : E) := potential_pair_cont (y:=y) (X:=fun z => R z X)
    (Y:=fun z => R z W) hj hw hφ (hc X) (hc W)
  have hr := Complex.continuous_ofReal.comp_continuousOn (hb (e (.inl i)) (e (.inr j)))
  have hi := Complex.continuous_ofReal.comp_continuousOn (hb (e (.inl i)) (e (.inl j)))
  suffices hh : ContinuousOn (fun z => Y z i j) s from hh.domRestrict
  apply (hr.add (hi.mul (continuousOn_const (c:=Complex.I)))).congr
  intro z hz
  dsimp only [Pi.add_apply,Function.comp_apply,Pi.mul_apply]
  rw [he z hz i j,Complex.mk_eq_add_mul_I]

/-- Specializing the comparison fields to zero weight recovers the
underlying unitary frame as a continuous section for each fixed vector. -/
theorem unweighted_cont {x : M} {s : Set ℝ} (h : ℝ → TangentSpace I₀ x)
    (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
    (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
    (J : EndField E M)
    (hc : ∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),
      P z 1 (MAKH.Transport.T (J x) 0 1 (h z) (U z) X)⟩ : TangentBundle I₀ M)) s) :
    ∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
      TangentBundle I₀ M)) s := by
  intro X
  apply (hc X).congr
  intro z _
  have hzero : MAKH.Transport.T (J x) 0 1 (h z) (U z) X = U z X := by
    change U z (X + MAKH.Transport.V (J x) 0 1 (h z) X) = _
    simp [MAKH.Transport.V_apply]
  dsimp only
  erw [hzero]

end MAKH.Orbit


