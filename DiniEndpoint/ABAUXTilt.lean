module

public import DiniEndpoint.ABLiftPatch
public import DiniEndpoint.ABTilt

/-! The tilt and vertical bounds for the same unitary patch. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open OrbitCenter Profile MAKH.AH Lift

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {u v w q c : M → ℝ} {x : M} {δ ρ K G A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

variable {J : EndField E M} {R D : ℝ}

theorem patch_tilt (J : EndField E M) (R : ℝ) (hδ : 0 < δ) (hD : 1 ≤ D) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ x : M, ∀ e : AtlasFrame I₀ M, Patch J R δ D x e →
      ∀ z : TangentSpace I₀ x, ‖z‖ < min r δ →
      (∃ P, TiltControl (E:=E) x (based e x) z P C) ∧
      ∀ w : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w → ∀ A : ℝ, 0 ≤ A → MAKH.AB.JetBound (E:=E) w A →
        ‖Jet.d2 (base (I:=I₀) w x) z‖ ≤ C*A := by
  obtain ⟨r,B,hr,hB,hv⟩ := uniform_vertical (M:=M) (E:=E)
  let C := D + (4*(B+1)+1)*D + B + 2*(B+1)
  have hCB : B ≤ C := by unfold C; nlinarith
  have hC : 2*(B+1) ≤ C := by unfold C; nlinarith
  refine ⟨r,C,hr,by linarith only [hC,hB],?_⟩
  intro x e patch z hz
  let F := based e x
  have hF : SmoothFrame (I:=I₀) (x:=x) δ F := patch.smooth
  have hp := patch.change.regular
  obtain ⟨⟨P,hP⟩,h₂⟩ := hv x z (lt_min_iff.mp hz).1
  refine ⟨⟨P,?_,?_⟩,?_⟩
  case refine_3 =>
    intro w hw A hA ha
    exact (h₂ w hw A hA ha).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC hA)
  · intro X hX w hw A hA ha
    exact (hP X hX w hw A hA ha).trans (by gcongr)
  intro v w hu hw A hA ha X Y hX
  have he {f : M → ℝ} (h : ContMDiff I₀ 𝓘(ℝ) ∞ f) :
      fderiv ℝ (base (I:=I₀) f x) 0 = mvfderiv I₀ f x := by
    ext U
    exact (central_jet h x U).1
  have h₀ (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
      |Jet.d2 (endpoint (I:=I₀) (x:=x) φ F) 0 (X,-X) (0,X)| ≤
        ‖fderiv ℝ (base (I:=I₀) φ x) 0‖ * D :=
    zero_transfer (e x) hp (base_smooth hφ x)
      (endpoint_smooth hF hφ 0 (by simpa using hδ) 0)
      (based_eq patch.normal patch.radius e x φ) hδ X hX
  have hk := mixed_transfer (e x) hp (base_smooth hw x)
    (fun v => endpoint_smooth hF hw 0 (by simpa using hδ) v)
    (based_eq patch.normal patch.radius e x w) (min_le_right r δ)
    ((congrArg norm (he hw)).trans_le (ha x).1)
    (fun a haa => (hv x a (lt_min_iff.mp haa).1).2 w hw A hA ha) X hX
  have hm := mixed_error hu hw hδ hF hX hz h₀ hk
  rw [he (f:=v-w) (hu.sub hw)] at hm
  let T := Jet.d2 (base (I:=I₀) w x) z
  let R := Jet.d2 (endpoint (I:=I₀) (x:=x) w F) (0,z)
  have hT : |T Y X| ≤ 2*((B+1)*A)*‖Y‖ := by
    rw [← Real.norm_eq_abs]
    have h := (T Y).le_opNorm X
    rw [hX,mul_one] at h
    exact h.trans ((T.le_opNorm Y).trans (mul_le_mul_of_nonneg_right
      (h₂ w hw A hA ha) (norm_nonneg _)))
  have hp := hP X hX w hw A hA ha
  have hR : R (X,Y) (0,X) = R (X,-X) (0,X) + T X X + T Y X := by
    rw [show (X,Y) = (X,-X) + ((0:TangentSpace I₀ x),X) + (0,Y) by simp,
      map_add,map_add,_root_.add_apply,_root_.add_apply]
    rw [show R (0,X) (0,X) = T X X from fiber_jet hw hδ hF z X X,
      show R (0,Y) (0,X) = T Y X from fiber_jet hw hδ hF z Y X]
  let G := ‖mvfderiv I₀ (v-w) x‖
  have hsize : G*D + (2*(2*((B+1)*A))+A)*D*‖z‖ + B*A*‖z‖ + 2*((B+1)*A)*‖Y‖ ≤
      C*(G + A*(‖z‖ + ‖Y‖)) := by
    have hg : 0 ≤ G := norm_nonneg (mvfderiv I₀ (v-w) x)
    unfold C
    apply sub_nonneg.mp
    ring_nf
    positivity
  rw [hR]
  dsimp [G] at hsize
  dsimp [R,T] at *
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hm,abs_le.mp hT,abs_le.mp hp,hsize]

end MAKH.AB.Auxiliary
