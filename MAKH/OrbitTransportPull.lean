module

public import MAKH.OrbitTransportScale
public import MAKH.OrbitTransportMatrixCont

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
set_option maxHeartbeats 4000000


open MeasureTheory MAKH.Profile

/-- Pull back the actual positive potential form by the unitary frame
from the orbit construction. The uniform log-determinant error includes
the background volume ratio and is independent of the solution and b. -/
theorem pullback_family_c2 [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {φ F : M → ℝ} {b R R₀ : ℝ} {Ω : ℝ → ℝ}, solution n hw hχ φ F b →
      IsDataModulus F Ω R₀ → R ≤ R₀ →
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h Paired.segment →
      (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
        J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) →
      (∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
        TangentBundle I₀ M)) Paired.segment) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
      ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
        (Y V : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ X, Paired.matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧ ContinuousOn Y Paired.segment ∧
      (∀ z ∈ Paired.segment, (Y z).PosDef) ∧ ContinuousOn V Paired.segment ∧
      (∫ z, V z ∂intervalLaw) = 0 ∧ (∀ z ∈ Paired.segment, ‖V z‖ ≤ 2*‖ξ‖*R) ∧
      (∀ X, 2*Paired.matVal A (f X) = 2*‖X‖^2 + hessian I₀ φ x X X +
        hessian I₀ φ x (J x X) (J x X) + mvfderiv I₀ φ x (TwoPoint.raw J x X X)) ∧
      ∀ z ∈ Paired.segment, Real.log A.det.re - Real.log (Y z).det.re ≤ Ω R + C * R ∧
        ∀ X, let y := riemannianExp I₀ M x (h z)
             let Z : TangentSpace I₀ y := P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
             2*Paired.matVal (star (1+V z)*Y z*(1+V z)) (f X) =
               2*‖Z‖^2 + hessian I₀ φ y Z Z + hessian I₀ φ y (J y Z) (J y Z) +
               mvfderiv I₀ φ y (TwoPoint.raw J y Z Z) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
    (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨C,hC,hρ⟩ := density_modulus hd hj hw hχ
  refine ⟨C,hC,?_⟩
  intro φ F b R R₀ Ω hs hmod hR x h hh hm hr P U hP hi hc ξ p hp
  obtain ⟨ρ,hvol,hlog⟩ := hρ φ F b hs
  have ho (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,
      map_neg,hw.2.1,neg_neg]
  obtain ⟨S,e,f,he,hcoord,hI,hN⟩ := fixed_basis (D:=TangentSpace I₀ x) hd rfl (J x) (hj.2 x) ho
  obtain ⟨A,hA,ha,_,hq⟩ := point_matrix hj hg hs (ρ:=ρ) hvol x S e he
  choose! Y hY using fun z (hz : z ∈ Paired.segment) =>
    transported_matrix hj hg hs (ρ:=ρ) hvol S e he f hcoord (hP z hz) (U:=U z) (hi z hz)
  let L := matrixScale f (J x) ξ p
  refine ⟨f,A,Y,fun z => L (h z),hN,hA,?_,fun z hz => (hY z hz).1,
    L.continuous.comp_continuousOn hh,?_,?_,?_,?_⟩
  · exact frame_matrix_cont hj hw hs.1 (fun z => riemannianExp I₀ M x (h z))
      (fun z X => P z 1 (U z (S X))) (fun X => hc (S X)) e Y (fun z hz => (hY z hz).2.2.1)
  · rw [L.integral_comp_comm (Paired.law_int hh),hm,map_zero]
  · intro z hz
    exact (matrixScale_norm f ξ (hj.2 x) ho hI hN hp (h z)).trans
      (mul_le_mul_of_nonneg_left (hr z hz) (by positivity))
  · intro X
    obtain ⟨X,rfl⟩ := S.surjective X
    rw [hcoord]
    exact hq X
  intro z hz
  obtain ⟨_,hy,_,hq'⟩ := hY z hz
  constructor
  · rw [ha,hy]
    have hd' := (dist_riemannianExp_le (I:=I₀) x (h z)).trans (hr z hz)
    refine (le_abs_self _).trans ((hlog Ω R₀ hmod.2.2.2.2.2.2 x _ (hd'.trans hR)).trans ?_)
    exact add_le_add (hmod.2.2.2.1 ⟨dist_nonneg,hd'.trans hR⟩ ⟨dist_nonneg.trans hd',hR⟩ hd')
      (mul_le_mul_of_nonneg_left hd' hC)
  · intro X
    dsimp only [L]
    rw [matrixScale_quadratic f ξ (hj.2 x) hI]
    exact hq' (X + MAKH.Transport.V (J x) ξ p (h z) X)

/-- The smooth version in the setting of the orbit second variation. -/
theorem pullback_family [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {φ F : M → ℝ} {b R R₀ : ℝ} {Ω : ℝ → ℝ}, solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → IsDataModulus F Ω R₀ → R ≤ R₀ →
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h Paired.segment →
      (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
        J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) →
      (∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
        TangentBundle I₀ M)) Paired.segment) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
      ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
        (Y V : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ X, Paired.matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧ ContinuousOn Y Paired.segment ∧
      (∀ z ∈ Paired.segment, (Y z).PosDef) ∧ ContinuousOn V Paired.segment ∧
      (∫ z, V z ∂intervalLaw) = 0 ∧ (∀ z ∈ Paired.segment, ‖V z‖ ≤ 2*‖ξ‖*R) ∧
      (∀ X, 2*Paired.matVal A (f X) = 2*‖X‖^2 + hessian I₀ φ x X X +
        hessian I₀ φ x (J x X) (J x X) + mvfderiv I₀ φ x (TwoPoint.raw J x X X)) ∧
      ∀ z ∈ Paired.segment, Real.log A.det.re - Real.log (Y z).det.re ≤ Ω R + C * R ∧
        ∀ X, let y := riemannianExp I₀ M x (h z)
             let Z : TangentSpace I₀ y := P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
             2*Paired.matVal (star (1+V z)*Y z*(1+V z)) (f X) =
               2*‖Z‖^2 + hessian I₀ φ y Z Z + hessian I₀ φ y (J y Z) (J y Z) +
               mvfderiv I₀ φ y (TwoPoint.raw J y Z Z) := by
  obtain ⟨C,hC,h⟩ := pullback_family_c2 hd hj hw hχ hg
  exact ⟨C,hC,fun hs _ hmod hR => h hs hmod hR⟩

end MAKH.Orbit

