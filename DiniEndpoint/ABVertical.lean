module

public import DiniEndpoint.ABFiber
public import MAKH.AccelDifferential
public import MAKH.AccelExpansion
public import MAKH.OrbitTransportBlocks
public import MAKH.OrbitTransportHessian
public import MAKH.OrbitCentral

/-! A uniform vertical jet estimate in exponential coordinates. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace MAKH.AB
open OrbitCenter Profile GeoPath CovariantDerivative

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {u v w q c : M → ℝ} {x : M} {δ ρ K G A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "V" => TangentSpace I₀ x
variable {F : OrbitCenter.Frame (I:=𝓘(ℝ,E)) x} {X z : TangentSpace 𝓘(ℝ,E) x}

omit [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] in
theorem fixed_radial (x : M) :
    ∃ P, Accel.Radial (x:=x) (0 : TangentSpace I₀ x) P ∧
      ∀ z X : TangentSpace I₀ x, Accel.endpoint x 0 P z X = fun t : ℝ => riemannianExp I₀ M x (z+t • X) := by
  have he : maximalGeodesic I₀ M x 0 = fun _ => x := by
    funext t
    rw [← riemannianExp_smul,smul_zero,riemannianExp_zero]
  unfold Accel.Radial Accel.endpoint
  generalize maximalGeodesic I₀ M x (0:TangentSpace I₀ x) = f at he ⊢
  subst f
  refine ⟨fun _ => LinearMap.id,⟨fun Z => rfl,Eventually.of_forall fun t Z =>
    ⟨contMDiffAt_const,?_⟩⟩,fun z X => rfl⟩
  exact alongCurve_const_of_hasDerivAt (leviCivitaConnection I₀ M) x (hasDerivAt_const t Z)

theorem vertical_geometry :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < r →
    ∃ P : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x z),
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
        let γ := fun t : ℝ => riemannianExp I₀ M x (z + t • X)
        let Y : TangentSpace I₀ (riemannianExp I₀ M x z) := curveVelocity I₀ γ 0
        ‖Y - P X‖ ≤ C*‖z‖^2 ∧
        ‖acceleration (leviCivitaConnection I₀ M) γ 0‖ ≤ C*‖z‖ := by
  obtain ⟨ρ,K,hρ,hK,hex⟩ := Accel.expansion_uniform (M:=M) (E:=E) zero_lt_one
  obtain ⟨B,b,hB,hb,hblock⟩ := Orbit.affine_blocks (M:=M) (E:=E)
  obtain ⟨s,hs,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  refine ⟨min ρ (min b s),max K B,by positivity,lt_max_of_lt_left hK,?_⟩
  intro x z hz
  obtain ⟨hz',hh⟩ := lt_min_iff.mp hz
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hh
  obtain ⟨P,hP,hP₀⟩ := radial_transport hn z hz₂
  obtain ⟨U,hU⟩ := (hP 1 (right_mem_Icc.mpr zero_le_one)).1
  obtain ⟨S,hS,he⟩ := fixed_radial (E:=E) x
  obtain ⟨_,_,ht⟩ := hex x 0 (by simp)
  have hu : maximalGeodesic I₀ M x z 1 = riemannianExp I₀ M x z :=
    (riemannianExp_def x z).symm
  have tr {p : M} (T : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ p) (hp : p = riemannianExp I₀ M x z) :
      ∃ Q : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x z), ∀ Y, Q Y = T Y := by
    subst p
    exact ⟨T,fun _ => rfl⟩
  obtain ⟨Q,hQ⟩ := tr U hu
  refine ⟨Q,?_⟩
  intro X hX γ Y
  have hγ := he z X
  obtain ⟨hr,he₀⟩ := Accel.endpoint_smooth x hS z X
  rw [hγ] at he₀
  constructor
  · have ht' := hblock hS z X hz₁ hP hP₀
    dsimp only at ht'
    unfold Accel.endpoint at hγ
    rw [hγ,zero_add,norm_zero,hX,zero_add,mul_one] at ht'
    dsimp [Y,γ]
    rw [hQ,← hU]
    exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · let a := acceleration (leviCivitaConnection I₀ M) γ 0
    let Z := U.symm a
    have hp : P 1 Z = a := by rw [hU]; exact U.apply_symm_apply _
    have hne : ‖a‖ = ‖Z‖ := by
      have hh {p q : M} (v : TangentSpace I₀ p) (he : p = q) :
          let W : TangentSpace I₀ q := v
          ‖v‖ = ‖W‖ := by subst q; rfl
      exact (hh (q:=maximalGeodesic I₀ M x z 1) a he₀).trans (U.symm.norm_map a).symm
    have hh := (ht z X hz'.le hX.le S hS P hP hP₀ Z (by rw [hγ]; exact hp)).1
    exact hne.trans_le (hh.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))


/-- The vertical entry of the test is the Hessian of the exponential
pullback, up to a uniform first-order error in the displacement. -/
theorem vertical_comparison :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < r →
    ∃ P : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x z),
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 → ∀ w : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w →
      ∀ A : ℝ, 0 ≤ A →
      let y := riemannianExp I₀ M x z
      ‖mvfderiv I₀ w y‖ ≤ A →
      (∀ a b : TangentSpace I₀ y, |hessian I₀ w y a b| ≤ A*‖a‖*‖b‖) →
      |Jet.d2 (base (I:=I₀) w x) z X X - hessian I₀ w y (P X) (P X)| ≤
        C*A*‖z‖ := by
  obtain ⟨r,C,hr,hC,hgeo⟩ := vertical_geometry (M:=M) (E:=E)
  refine ⟨min r 1,C*(C+2)+C,by positivity,by positivity,?_⟩
  intro x z hz
  obtain ⟨hz',hz₁⟩ := lt_min_iff.mp hz
  obtain ⟨P,hP⟩ := hgeo x z hz'
  refine ⟨P,?_⟩
  intro X hX w hw A hA y hg hh
  let γ := fun t : ℝ => riemannianExp I₀ M x (z+t • X)
  let Y : TangentSpace I₀ y := curveVelocity I₀ γ 0
  let α : TangentSpace I₀ y := acceleration (leviCivitaConnection I₀ M) γ 0
  have he : γ 0 = y := by simp [γ,y]
  have hs : ContMDiffAt 𝓘(ℝ) I₀ ∞ γ 0 := (exp_smooth x _).comp 0
    (show ContDiff ℝ ∞ (fun t : ℝ => z+t • X) by fun_prop).contMDiff.contMDiffAt
  have hw' : ContMDiff I₀ 𝓘(ℝ) 2 w := hw.of_le (by simp)
  have hj : Jet.d2 (base (I:=I₀) w x) z X X =
      hessian I₀ w y Y Y + mvfderiv I₀ w y α := by
    have he' {a b : M} (hab : a = b) (v q : TangentSpace I₀ a) :
        hessian I₀ w a v v + mvfderiv I₀ w a q =
        hessian I₀ w b v v + mvfderiv I₀ w b q := by subst b; rfl
    exact (Chart.deriv_deriv_line
      (((base_smooth hw x).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x:=z)) X).symm.trans
      ((Accel.scalar_acceleration hw' hs).trans (he' he _ _))
  obtain ⟨hY,hα⟩ := hP X hX
  have hα' : ‖α‖ ≤ C*‖z‖ := by
    have he' {a b : M} (hab : a = b) (v : TangentSpace I₀ a) :
        let q : TangentSpace I₀ b := v
        ‖q‖ = ‖v‖ := by subst b; rfl
    exact (he' he (acceleration (leviCivitaConnection I₀ M) γ 0)).trans_le hα
  have hY' : |hessian I₀ w y Y Y - hessian I₀ w y (P X) (P X)| ≤
      C*(C+2)*A*‖z‖^2 := by
    have h := Orbit.velocity_hessian (y:=y) (Y:=Y) (T:=P X) (A:=1) (L:=A)
      (d:=0) (D:=0) hw' zero_le_one hA hC.le
      (by simpa using hh) (norm_nonneg z) hz₁.le le_rfl (by simp)
      (by simp [hX]) (by simpa using hY)
    simpa using h
  have h₂ : |mvfderiv I₀ w y α| ≤ A*(C*‖z‖) :=
    (le_opNorm _ _).trans (mul_le_mul hg hα' (norm_nonneg _) hA)
  rw [hj,add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add hY' h₂).trans ?_)
  have hl : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ C*(C+2)*A by positivity)]

end MAKH.AB
