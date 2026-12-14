module
public import MAKH.AccelModulus

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open MAKH.Riemannian MAKH.AH MeasureTheory MAKH.Profile
open scoped RealInnerProductSpace
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MAKH.Paired (matVal)
open MAKH.OrbitCenter (base)
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- The chosen assignment is linear in the real direction, including
non-unit vectors, and all its fields are centered. -/
theorem real_assignment {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {j : V →L[ℝ] V} {d : V →L[ℝ] V →L[ℝ] V}
    {ξ : V →L[ℝ] ℝ} {h : ℝ → V} {p G N r : ℝ}
    (hj : ∀ X, ‖j X‖ = ‖X‖) (hG : ‖ξ‖ ≤ G) (hN : ∀ v, ‖d v‖ ≤ N*‖v‖)
    (hN' : 0 ≤ N) (hp : 1 ≤ p) (hh : ContinuousOn h S₀)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hb : ∀ z ∈ S₀, ‖h z‖ ≤ 4*r) :
    let H := Paired.chosen j d ξ p h
    IsLinearMap ℝ H ∧ ∀ X, ContinuousOn (H X) S₀ ∧ (∫ z,H X z ∂intervalLaw) = 0 ∧
      ∀ z ∈ S₀, ‖H X z‖ ≤ (4*(2*G+N/2))*r*‖X‖ := by
  intro H
  have h0 := (norm_nonneg _).trans hG
  refine ⟨⟨fun X Y => funext fun z => map_add (MAKH.Transport.H j d ξ p (h z)) X Y,
    fun c X => funext fun z => map_smul (MAKH.Transport.H j d ξ p (h z)) c X⟩,?_⟩
  intro X
  refine ⟨((MAKH.Transport.H j d ξ p).flip X).continuous.comp_continuousOn hh,
    (MAKH.Transport.variations_mean j d ξ p (law_int hh) hz X).2,?_⟩
  intro z hzs
  have h₁ (Z : V) : |ξ Z| ≤ G*‖Z‖ := (ξ.le_opNorm Z).trans (by gcongr)
  have h₂ : |ξ X|+|ξ (j X)| ≤ 2*G*‖X‖ := by
    have hX := h₁ (j X)
    rw [hj] at hX
    linarith only [hX,h₁ X]
  change ‖MAKH.Transport.V j ξ p (h z) X + MAKH.Transport.generator j (d (h z)) X‖ ≤ _
  calc
    _ ≤ ‖MAKH.Transport.V j ξ p (h z) X‖ + ‖MAKH.Transport.generator j (d (h z)) X‖ :=
      norm_add_le _ _
    _ ≤ (|ξ X|+|ξ (j X)|)*‖h z‖ + ‖MAKH.Transport.generator j (d (h z))‖ * ‖X‖ :=
      add_le_add (MAKH.Transport.V_bound hj ξ hp _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (2*G*‖X‖)*‖h z‖ + (N*‖h z‖/2)*‖X‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ((MAKH.Transport.generator_norm hj).trans
          (div_le_div_of_nonneg_right (hN _) zero_le_two)) (norm_nonneg _))
    _ = (2*G+N/2)*‖h z‖*‖X‖ := by ring
    _ ≤ (2*G+N/2)*(4*r)*‖X‖ := by gcongr;exact hb z hzs
    _ = _ := by ring

set_option maxHeartbeats 2300000 in
/-- First-order stationarity and nonnegative radial second variation at
the actual maximum. Both are valid for any radial parallel developments. -/
theorem stationary :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {φ w : M → ℝ} {x : M} {h : ℝ → TangentSpace I₀ x}
      {r R ρ B m : ℝ} {θ : ℝ → ℝ},
    ContMDiff I₀ 𝓘(ℝ) ∞ φ → ContMDiff I₀ 𝓘(ℝ) ∞ w →
    ContinuousOn h S₀ → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) → (∫ z,h z ∂intervalLaw) = 0 →
    r ∈ Ioo 0 R → 8*r ≤ δ → 8*r ≤ ρ →
    cost intervalLaw id B h = r^2 → ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ →
    IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m →
    ∀ P : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P Z)) →
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    ∀ X : TangentSpace I₀ x,
      let g := fun z => deriv (φ ∘ endpoint x X (P X) (h z) 0) 0
      ContinuousOn g S₀ ∧ (∫ z,g z ∂intervalLaw) - mvfderiv I₀ φ x X = L*r^2 * ξ X ∧
      ∀ H : TangentSpace I₀ x → ℝ → TangentSpace I₀ x,
        ContinuousOn (H X) S₀ → (∫ z,H X z ∂intervalLaw) = 0 →
        0 ≤ radialValue x φ w B r p q L h H P X := by
  obtain ⟨δ,hδ,hf⟩ := OrbitCenter.uniform_frames (I:=I₀) (M:=M)
  refine ⟨δ,hδ,?_⟩
  intro φ w x h r R ρ B m θ hφ hw hh hb hz hr hδ' hρ he hθ hθ' hi hm hv P hP L p q ξ X g
  obtain ⟨F,hF⟩ := hf x
  have hF' : OrbitCenter.SmoothFrame (8*r) F :=
    ⟨hF.1,fun Z hZ => hF.2 Z (hZ.trans_le hδ')⟩
  have ht : 0 < 8*r := mul_pos (by norm_num) hr.1
  have hh' : ∀ z ∈ S₀, ‖h z‖ ≤ 8*r/2 := fun z h => by linarith only [hb z h]
  have hdata := OrbitCenter.data (m:=m) hF' ht hφ hw hh hh' hz hr he hθ hθ' hi
  have hmax := OrbitCenter.maximizes hF.1 hρ hm hv (he.symm ▸ pow_pos hr.1 2)
  obtain ⟨hc,hg⟩ := radial_first x hF' ht (hP X) hφ hdata hmax
  refine ⟨hc,hg,?_⟩
  intro H hH hH'
  obtain ⟨_,_,_,hp,hq⟩ := radial_Q x hF' ht (hP X) hφ hdata hmax hH hH'
  unfold radialValue
  rw [← (central_jet hφ x X).2]
  exact hp.trans_eq hq

end MAKH.Accel
