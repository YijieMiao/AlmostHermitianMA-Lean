module

public import MAKH.OrbitTransportRawRadial
public import MAKH.OrbitTransportDriftAlgebra
public import MAKH.UnitaryRadial

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.Orbit
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.AB.Section51

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

/-- The expansion of the drift in Section 5.1, Step 4, tested against
each parallel unit vector. The derivative along the radial geodesic with
both arguments parallel is pairSlope. The two remaining terms account
for the change from parallel to unitary transport in both slots. -/
theorem radial_drift
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < ε →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x z t))
        (U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x z) P ∧ (∀ W, P 0 W = W) ∧
        (∀ X, ‖P 1 (U X)‖ = ‖X‖ ∧ J (maximalGeodesic I₀ M x z 1) (P 1 (U X)) =
          P 1 (U (J x X))) ∧
        let R := MAKH.Transport.R (J x) (nablaJ J x) z
        ‖U - (ContinuousLinearMap.id ℝ _ + R)‖ ≤ L * ‖z‖^2 ∧
        ∀ X Z : TangentSpace I₀ x, ‖X‖ = 1 → ‖Z‖ = 1 →
          let y := maximalGeodesic I₀ M x z 1
          let A := pairedRaw J x (LinearMap.id (R:=ℝ)) Z
          let f := fun (q : M) (V W : TangentSpace I₀ q) => ⟪TwoPoint.raw J q V V,W⟫
          let δ := ⟪TwoPoint.raw J y (P 1 (U X)) (P 1 (U X)),P 1 Z⟫ - ⟪TwoPoint.raw J x X X,Z⟫
          ‖δ‖ ≤ L * ‖z‖ ∧
          ‖δ - (pairSlope f x x X Z z + A (R X) X + A X (R X))‖ ≤ L * ‖z‖^2 := by
  obtain ⟨B,K,r,hB,hK,hr,hu⟩ := uniform_radial hJ hw hm
  obtain ⟨H,C,K',hH,hC,hK',hb⟩ := raw_radial hJ
  let a := B/2 + (K/2 + 3*B^2/4)
  have ha : 0 < a := by unfold a; positivity
  let C₀ := C+3*H*a
  let C₁ := K'+4*C*a+4*H*a+2*H*a^2
  let L := max a (max C₀ C₁)
  have haL : a ≤ L := le_max_left _ _
  have h₀L : C₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁L : C₁ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,r,ha.trans_le haL,hr,?_⟩
  intro x z hz
  obtain ⟨P,_,_,U,hP,h₀,_,_,_,h⟩ := hu x z hz
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨_,_,_,_,_,hi,_,hu₁,hu₂⟩ := h 1 h1
  rw [one_smul] at hu₂
  have hPn := hP.norm h1
  refine ⟨P,U 1,hP,h₀,fun X => ⟨(hPn _).trans (hi X).1,(hi X).2⟩,?_⟩
  intro R
  have hqa : K/2+3*B^2/4 ≤ a := by unfold a; linarith
  have hla : B/2 ≤ a := by unfold a; nlinarith
  have hq := hu₂.trans (mul_le_mul_of_nonneg_right hqa (sq_nonneg _))
  refine ⟨hq.trans (mul_le_mul_of_nonneg_right haL (sq_nonneg _)),?_⟩
  intro X Z hX hZ y A f δ
  let D := pairedRaw J y (P 1) Z
  obtain ⟨hA,hD,hc,hk⟩ := hb hP h₀ (fun t ht => (h t ht).1) X Z hX hZ
  have hn : ‖U 1 X‖ ≤ 2 := by rw [(hi X).1,hX];norm_num
  have hlin : ‖U 1 X - X‖ ≤ a*‖z‖*(1+0) := by
    have hh := (U 1 - ContinuousLinearMap.id ℝ _).le_opNorm X
    rw [hX,mul_one] at hh
    rw [add_zero,mul_one]
    exact hh.trans (hu₁.trans (by rw [show B*‖z‖/2 = B/2*‖z‖ by ring];gcongr))
  have hquad : ‖U 1 X - (X+R X)‖ ≤ a*‖z‖^2*(1+0) := by
    have hh := (U 1 - (ContinuousLinearMap.id ℝ _ + R)).le_opNorm X
    rw [hX,mul_one] at hh
    rw [add_zero,mul_one]
    exact hh.trans hq
  have herr := drift_scalar_error hH hC.le hK'.le ha.le (norm_nonneg z) (le_refl (0:ℝ))
    (A:=A) (D:=D) (W:=U 1 X) (F:=R X) (s:=pairSlope f x x X Z z)
    hX hn hlin hquad hA hD hc hk
  have he : δ = D (U 1 X) (U 1 X) - A X X := by
    unfold D A
    rw [pairedRaw_apply,pairedRaw_apply]
    rfl
  rw [he]
  simp only [add_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_one] at herr
  exact ⟨herr.1.trans (mul_le_mul_of_nonneg_right h₀L (norm_nonneg _)),
    herr.2.trans (mul_le_mul_of_nonneg_right h₁L (sq_nonneg _))⟩

end MAKH.AB.Section51
