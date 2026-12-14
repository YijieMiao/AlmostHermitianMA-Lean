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
open Matrix

-- Keep the complex-linearity of the coordinates explicit throughout.
open MAKH.Orbit MAKH.Intrinsic Module
set_option maxHeartbeats 4000000 in
private theorem pullback_coord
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
      (∀ X, f (J x X) = Complex.I • f X) ∧ (∀ X, Paired.matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧ ContinuousOn Y Paired.segment ∧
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
  refine ⟨f,A,Y,fun z => L (h z),hI,hN,hA,?_,fun z hz => (hY z hz).1,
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

private theorem det_scale {C G Λ r L s o₀ : ℝ} (hC : 0 ≤ C) (_hG : 0 ≤ G)
    (hΛ : 0 ≤ Λ) (hr : 0 < r) (hr' : r ≤ 1) (hL : 0 ≤ L) (ho₀ : 0 ≤ o₀)
    (hs : s-1 ≤ Λ*(L*r^2)) :
    (n:ℝ)*(s-1) + (4*o₀+C*(4*r)) + 8*n*(8*G*r)^2 ≤
      ((n:ℝ)*Λ+4+4*C+8*n*(8*G)^2)*(L*r^2+o₀+r) := by
  let b := L*r^2+o₀+r
  have hu : L*r^2 ≤ b := by unfold b; linarith
  have hv : o₀ ≤ b := by unfold b; linarith only [hr,mul_nonneg hL (sq_nonneg r)]
  have hw : r ≤ b := by unfold b; linarith only [ho₀,mul_nonneg hL (sq_nonneg r)]
  have hw' : r^2 ≤ b := le_trans (by nlinarith) hw
  calc
    _ ≤ (n:ℝ)*(Λ*b) + (4*b+C*(4*b)) + 8*n*((8*G)^2*b) := by
      have hh : s-1 ≤ Λ*b := hs.trans (mul_le_mul_of_nonneg_left hu hΛ)
      rw [mul_pow (8*G) r]
      gcongr
    _ = _ := by unfold b;ring

set_option maxHeartbeats 2900000 in
/-- Actual moving Hermitian matrices and the logarithmic determinant
deficit at the original modulus scale. P, U and ξ are fixed for all
directions of the comparison. -/
theorem projected_gap (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {G Λ : ℝ} (hG : 0 ≤ G) (hΛ : 0 ≤ Λ) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧
    ∀ {φ F : M → ℝ} {b r R L s : ℝ} {Ω : ℝ → ℝ},
    solution n hw hχ φ F b → IsDataModulus F Ω R → 0 < r → r < ρ → 4*r ≤ R →
    0 ≤ L → 0 < s → s-1 ≤ Λ*(L*r^2) →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h S₀ →
    (∫ z,h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
    ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
      (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
    (∀ z ∈ S₀, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
    (∀ z ∈ S₀, ∀ X, ‖U z X‖ = ‖X‖ ∧
      J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) →
    (∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
      TangentBundle I₀ M)) S₀) →
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p → ‖ξ‖ ≤ G →
    ∀ Q : TangentSpace I₀ x → ℝ, (∀ X, ‖X‖ = 1 → 0 ≤ Q X ∧
      Q X ≤ s * projected J φ x X - ∫ z,endProjected J φ x h P U ξ p z X ∂intervalLaw) →
    ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ))
      (A N : Matrix (Fin n) (Fin n) ℂ),
      (∀ X, f (J x X) = Complex.I • f X) ∧ (∀ X, matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧
      (∀ X, 2*matVal A (f X) = projected J φ x X) ∧
      (∀ X, 2*matVal N (f X) = ∫ z,endProjected J φ x h P U ξ p z X ∂intervalLaw) ∧
      (∃ W : ℝ → Matrix (Fin n) (Fin n) ℂ, ContinuousOn W S₀ ∧ N = (∫ z,W z ∂intervalLaw) ∧
        ∀ z ∈ S₀, ∀ X, 2*matVal (W z) (f X) = endProjected J φ x h P U ξ p z X) ∧
      (∀ X, ‖X‖ = 1 → 0 ≤ Q X ∧ Q X ≤ 2*matVal (s • A - N) (f X)) ∧
      N.PosDef ∧ N ≤ s • A ∧
      0 ≤ Real.log ((s • A).det.re / N.det.re) ∧
      Real.log ((s • A).det.re / N.det.re) ≤ K*(L*r^2+Ω r+r) := by
  obtain ⟨C,hC,hpull⟩ := pullback_coord hd hj hw hχ hg
  obtain ⟨ρ,hρ,hq⟩ := quarter_modulus (E:=E) (M:=M)
  refine ⟨(n:ℝ)*Λ+4+4*C+8*n*(8*G)^2,min ρ (1/(16*G+1)),by positivity,by positivity,?_⟩
  intro φ F b r R L s Ω hsol hmod hr hr' hr₀ hL hs hΛ' x h hh hz hh' P U hP hu hpc ξ p hp hξ Q hcmp
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr'
  have hsmall : 8*G*r ≤ 1/2 := by
    linarith only [(lt_div_iff₀ (show 0 < 16*G+1 by positivity)).mp hr₂,hr]
  obtain ⟨f,A,Y,V,hI,hf,hA,cY,hY,cV,hmean,hV,hcent,hend⟩ :=
    hpull hsol (hq hmod hr hr₁ hr₀) le_rfl x h hh hz hh' P U hP hu hpc ξ hp
  have hv (z) (h : z ∈ S₀) : ‖V z‖ ≤ 8*G*r :=
    (hV z h).trans (by linarith only [mul_le_mul_of_nonneg_right hξ hr.le])
  have ho (z) (h : z ∈ S₀) :
      Real.log A.det.re - Real.log (Y z).det.re ≤ 4*Ω r + C*(4*r) := by
    simpa only [show 4*r/4 = r by ring] using (hend z h).1
  let W := fun z => star (1+V z)*Y z*(1+V z)
  let N := ∫ z,W z ∂intervalLaw
  obtain ⟨hN,hdet⟩ := Paired.interval_deficit hA hs hY cY cV hmean hv hsmall ho
  have cT : ContinuousOn (fun z => 1+V z) S₀ := continuousOn_const.add cV
  have cW : ContinuousOn W S₀ := (cT.star.mul cY).mul cT
  have hvalue (X) : 2*matVal N (f X) = ∫ z,endProjected J φ x h P U ξ p z X ∂intervalLaw := by
    unfold N
    rw [Paired.matVal_mean cW,← integral_const_mul]
    exact integral_congr_ae (ae_segment.mono (fun z hz' => (hend z hz').2 X))
  have hmul (X) : matVal (s • A) (f X) = s * matVal A (f X) := by
    simp only [matVal,smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
  have hb (X) (hX : ‖X‖ = 1) :
      0 ≤ Q X ∧ Q X ≤ 2*(matVal (s • A) (f X) - matVal N (f X)) := by
    refine ⟨(hcmp X hX).1,?_⟩
    rw [hmul]
    have hcen : 2*matVal A (f X) = projected J φ x X := hcent X
    linarith only [(hcmp X hX).2,hvalue X,congrArg (s * ·) hcen]
  have hle : N ≤ s • A := by
    apply Paired.order_of_unit hN.isHermitian (hA.smul hs).isHermitian f
    intro X hx
    linarith only [(hb X hx).1,(hb X hx).2]
  refine ⟨f,A,N,hI,hf,hA,hcent,hvalue,⟨W,cW,rfl,fun z hz => (hend z hz).2⟩,?_,hN,hle,matrix_log_det_ratio_nonneg hN hle,?_⟩
  · intro X hX
    have hsub : matVal (s • A - N) (f X) = matVal (s • A) (f X) - matVal N (f X) := by
      simp only [matVal,sub_mulVec,dotProduct_sub,Complex.sub_re]
    rw [hsub]
    exact hb X hX
  · rw [Real.log_div (Complex.pos_iff.mp (hA.smul hs).det_pos).1.ne'
      (Complex.pos_iff.mp hN.det_pos).1.ne']
    have hrR : r ≤ R := by linarith
    have hω := hmod.2.2.1 r ⟨hr.le,hrR⟩
    apply hdet.trans
    rw [Fintype.card_fin]
    exact det_scale hC hG hΛ hr (hrR.trans hmod.2.1) hL hω hΛ'

end MAKH.Accel
