module
public import Geometry.RadialDrift
public import Geometry.Section51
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
local notation "LC" => leviCivitaConnection I₀ M

/-- Section 5.1, Step 4, before multiplication by aᵢ/2 and summation.
Choose Y = JX. Each term is tested on the same parallel unit vector Z.
The coefficient c includes two accelerations, the differential in the
base drift direction and the transported drift with the opposite sign. -/
theorem horizontal_coefficient
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (A B : TangentSpace I₀ p), ωg p A (J p B) = ⟪A,B⟫) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < r →
    ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x z t))
      (U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
      (F : ∀ T : TangentSpace I₀ x, ∀ t,
        TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x T t)),
      Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x z) P ∧ (∀ W, P 0 W = W) ∧
      (∀ T, Accel.Radial (x:=x) T (F T)) ∧
      (∀ T, ‖P 1 (U T)‖ = ‖T‖ ∧ J (maximalGeodesic I₀ M x z 1) (P 1 (U T)) =
        P 1 (U (J x T))) ∧
      let R := MAKH.Transport.R (J x) (nablaJ J x) z
      let y := maximalGeodesic I₀ M x z 1
      let γ := fun T => Accel.endpoint x T (F T) z (R T)
      let W : TangentSpace I₀ x → TangentSpace I₀ y := fun T => curveVelocity I₀ (γ T) 0
      let S : TangentSpace I₀ x → TangentSpace I₀ y := fun T => acceleration LC (γ T) 0
      (∀ X, ‖X‖ = 1 → ‖W X - P 1 (U X)‖ ≤ C*‖z‖^2) ∧
      ∀ X Y Z : TangentSpace I₀ x, ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 →
        let B := TwoPoint.raw J x X X
        let A := pairedRaw J x (LinearMap.id (R:=ℝ)) Z
        let f := fun (q : M) (V T : TangentSpace I₀ q) => ⟪TwoPoint.raw J q V V,T⟫
        let c := ⟪S X + S Y + W B - TwoPoint.raw J y (P 1 (U X)) (P 1 (U X)),P 1 Z⟫
        let L := ⟪-(LC).curvatureTensor x X z X - (LC).curvatureTensor x Y z Y + R B,Z⟫ -
          (pairSlope f x x X Z z + A (R X) X + A X (R X))
        |c| ≤ C*‖z‖ ∧ |c - L| ≤ C*‖z‖^2 := by
  obtain ⟨L,r₀,hL,hr₀,hd⟩ := radial_drift hJ hw hm
  obtain ⟨A,r₁,hA,hr₁,ha⟩ := corrected_differential hJ hw hm
  obtain ⟨D,r₂,hD,hr₂,hb⟩ := Orbit.affine_blocks (E:=E) (M:=M)
  obtain ⟨r₃,K,hr₃,hK,hk⟩ := curvature_expansion (E:=E) (M:=M) (B:=1+A) (by positivity)
  obtain ⟨H,hH,hh⟩ := uniform_raw J hJ
  let Q := D*(1+A)
  let C := 2*K*(1+A)+Q*(1+H)+A*H+L
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨C,min r₀ (min r₁ (min r₂ (min r₃ 1))),by unfold C; positivity,by positivity,?_⟩
  intro x z hz
  simp only [lt_min_iff] at hz
  obtain ⟨hz₀,hz₁,hz₂,hz₃,hz₄⟩ := hz
  obtain ⟨P,U,hP,h₀,hi,hu,hd'⟩ := hd x z hz₀
  obtain ⟨_,_,_,_,_,hR,_,_⟩ := ha x z hz₁
  choose F hF using fun T : TangentSpace I₀ x => Accel.radial_exists (E:=E) (M:=M) (x:=x) T
  refine ⟨P,U,F,hP,h₀,hF,hi,?_⟩
  intro R y γ W S
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hr (T : TangentSpace I₀ x) : ‖R T‖ ≤ A*‖z‖*‖T‖ :=
    (R.le_opNorm T).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hv (T : TangentSpace I₀ x) : ‖W T - P 1 (T + R T)‖ ≤ Q*‖z‖^2*‖T‖ := by
    have h := hb (hF T) z (R T) hz₂ hP h₀
    rw [riemannianExp_def x z] at h
    refine h.trans ?_
    have hrt := (hr T).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hA.le hz₄.le) (norm_nonneg _))
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left hrt (show 0 ≤ D*‖z‖^2 by positivity)]
  constructor
  · intro X hX
    have hv' := hv X
    rw [hX,mul_one] at hv'
    have he : ‖P 1 (X + R X) - P 1 (U X)‖ ≤ L*‖z‖^2 := by
      rw [← map_sub,hP.norm ht,norm_sub_rev]
      have h := (U - (ContinuousLinearMap.id ℝ _ + R)).le_opNorm X
      rw [hX,mul_one] at h
      exact h.trans hu
    refine (norm_sub_le_norm_sub_add_norm_sub (W X) (P 1 (X+R X)) _).trans ((add_le_add hv' he).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold C
    nlinarith
  intro X Y Z hX hY hZ B G f c l
  have test (T : TangentSpace I₀ y) : |⟪T,P 1 Z⟫| ≤ ‖T‖ := by
    simpa only [hP.norm ht,hZ,mul_one] using abs_real_inner_le_norm T (P 1 Z)
  have acc (T : TangentSpace I₀ x) (hT : ‖T‖ = 1) :
      |⟪S T,P 1 Z⟫| ≤ K*‖z‖ ∧
      |⟪S T,P 1 Z⟫+⟪(LC).curvatureTensor x T z T,Z⟫| ≤ K*(1+A)*‖z‖^2 := by
    obtain ⟨I,hI⟩ := (hP 1 ht).1
    let V := I.symm (S T)
    have he : P 1 V = S T := by rw [hI]; exact I.apply_symm_apply _
    have ht' := hr T
    rw [hT,mul_one] at ht'
    obtain ⟨hs,he'⟩ := hk x T (by linarith) z (R T) hz₃.le
      (ht'.trans ((mul_le_of_le_one_right hA.le hz₄.le).trans (by linarith)))
      (F T) (hF T) P hP h₀ V he
    rw [← he,hP.inner ht,← inner_add_left]
    constructor
    · simpa only [hZ,mul_one] using (abs_real_inner_le_norm V Z).trans
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    · refine (abs_real_inner_le_norm _ Z).trans ?_
      rw [hZ,mul_one]
      refine he'.trans ?_
      linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ K*‖z‖ by positivity)]
  have hB : ‖B‖ ≤ H := by simpa only [hX,mul_one] using hh x X X
  have hB₁ : |⟪R B,Z⟫| ≤ A*‖z‖*H := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hZ,mul_one]
    exact (hr B).trans (by gcongr)
  have hB₂ : |⟪W B,P 1 Z⟫ - (⟪B,Z⟫+⟪R B,Z⟫)| ≤ Q*‖z‖^2*H := by
    have h := (test _).trans ((hv B).trans (mul_le_mul_of_nonneg_left hB
      (show 0 ≤ Q*‖z‖^2 by positivity)))
    rwa [inner_sub_left,hP.inner ht,inner_add_left] at h
  obtain ⟨hx,hx'⟩ := acc X hX
  obtain ⟨hy,hy'⟩ := acc Y hY
  obtain ⟨hd₁,hd₂⟩ := hd' X Z hX hZ
  rw [Real.norm_eq_abs] at hd₁ hd₂
  dsimp only [c,l,B,G,f] at *
  simp only [inner_add_left,inner_sub_left,inner_neg_left]
  unfold C
  have hq := mul_le_mul_of_nonneg_left (show ‖z‖^2 ≤ ‖z‖ by nlinarith [norm_nonneg z])
    (show 0 ≤ Q*H by positivity)
  constructor
  · rw [abs_le] at hx hy hd₁ hB₂ hB₁ ⊢
    constructor <;> linarith only [hx,hy,hd₁,hB₂,hB₁,hq,
      show 0 ≤ K*A*‖z‖ by positivity,show 0 ≤ Q*‖z‖ by positivity]
  · rw [abs_le] at hx' hy' hd₂ hB₂ ⊢
    constructor <;> linarith only [hx',hy',hd₂,hB₂,show 0 ≤ A*H*‖z‖^2 by positivity,
      show 0 ≤ Q*‖z‖^2 by positivity]

end MAKH.AB.Section51
