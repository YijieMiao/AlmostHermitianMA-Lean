module

public import DiniEndpoint.ABVertical
public import MAKH.OrbitCentral

/-! The mixed and vertical errors at a contact, with constants uniform in the centre. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace MAKH.AB
open OrbitCenter Profile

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

def JetBound (w : M → ℝ) (A : ℝ) : Prop :=
  ∀ y : M, ‖mvfderiv I₀ w y‖ ≤ A ∧
    ∀ a b : TangentSpace I₀ y, |hessian I₀ w y a b| ≤ A*‖a‖*‖b‖

def VerticalBound (x : M) (z : TangentSpace I₀ x)
    (P : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x z)) (C : ℝ) : Prop :=
  ∀ X : TangentSpace I₀ x, ‖X‖ = 1 → ∀ w : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w →
  ∀ A : ℝ, 0 ≤ A → JetBound (E:=E) w A →
  |Jet.d2 (base (I:=I₀) w x) z X X -
    hessian I₀ w (riemannianExp I₀ M x z) (P X) (P X)| ≤ C*A*‖z‖

theorem pullback_bound (hw : ContMDiff I₀ 𝓘(ℝ) ∞ w) (hA : 0 ≤ A)
    (ha : JetBound (E:=E) w A) {C : ℝ} (hC : 0 ≤ C) (hz : ‖z‖ ≤ 1)
    {P : V ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x z)}
    (hp : VerticalBound (E:=E) x z P C) :
    ‖Jet.d2 (base (I:=I₀) w x) z‖ ≤ 2*((C+1)*A) := by
  let T := Jet.d2 (base (I:=I₀) w x) z
  have hs : ∀ a b, T a b = T b a :=
    ((base_smooth hw x).contDiffAt).isSymmSndFDerivAt (by simp)
  have hl (X : V) (hX : ‖X‖ = 1) : |T X X| ≤ (C+1)*A := by
    have hx := (ha _).2 (P X) (P X)
    rw [P.norm_map,hX,mul_one,mul_one] at hx
    have h₁ := hp X hX w hw A hA ha
    have h₂ := mul_le_of_le_one_right (mul_nonneg hC hA) hz
    dsimp [T]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hx,abs_le.mp h₁])
  refine Jet.bilinear_bound (by positivity) hs ?_
  intro v hv
  by_cases he : v = 0
  · simpa [he] using (show 0 ≤ (C+1)*A by positivity)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,he]
  have he' : T v v = ‖v‖^2 * T u u := by
    conv_lhs =>
      rw [show v = ‖v‖ • u from (smul_inv_smul₀ (norm_ne_zero_iff.mpr he) _).symm]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,sq,mul_assoc]
  rw [he',abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans
    (hl u hu)

theorem uniform_vertical :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < r →
    (∃ P, VerticalBound (E:=E) x z P C) ∧
    ∀ w : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w → ∀ A : ℝ, 0 ≤ A → JetBound (E:=E) w A →
      ‖Jet.d2 (base (I:=I₀) w x) z‖ ≤ 2*((C+1)*A) := by
  obtain ⟨r,C,hr,hC,h⟩ := vertical_comparison (M:=M) (E:=E)
  refine ⟨min r 1,C,by positivity,hC,?_⟩
  intro x z hz
  obtain ⟨hz',h₁⟩ := lt_min_iff.mp hz
  obtain ⟨P,hP⟩ := h x z hz'
  have hp : VerticalBound (E:=E) x z P C :=
    fun X hX w hw A hA ha => hP X hX w hw A hA (ha _).1 (ha _).2
  exact ⟨⟨P,hp⟩,fun w hw A hA ha => pullback_bound hw hA ha hC.le h₁.le hp⟩


def TiltControl (x : M) (F : Frame (I:=I₀) x) (z : TangentSpace I₀ x)
    (P : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x z)) (C : ℝ) : Prop :=
  VerticalBound (E:=E) x z P C ∧
  ∀ v w : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ v → ContMDiff I₀ 𝓘(ℝ) ∞ w →
  ∀ A : ℝ, 0 ≤ A → JetBound (E:=E) w A →
  ∀ X Y : TangentSpace I₀ x, ‖X‖ = 1 →
  |(fderiv ℝ (covector (I:=I₀) (x:=x) v F) 0 X X -
      Jet.d2 (endpoint (I:=I₀) (x:=x) w F) (0,z) (X,Y) (0,X)) -
    (hessian I₀ v x X X - hessian I₀ w (riemannianExp I₀ M x z) (P X) (P X))| ≤
      C*(‖mvfderiv I₀ (v-w) x‖ + A*(‖z‖ + ‖Y‖))

theorem uniform_tilt :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x : M,
    ∃ F : Frame (I:=I₀) x, SmoothFrame (I:=I₀) (x:=x) r F ∧
      ∀ z : TangentSpace I₀ x, ‖z‖ < r → ∃ P, TiltControl (E:=E) x F z P C := by
  obtain ⟨r,B,hr,hB,hv⟩ := uniform_vertical (M:=M) (E:=E)
  obtain ⟨δ,D,hδ,hD,hf⟩ := controlled_frames (M:=M) (I:=I₀)
  let C := D + (4*(B+1)+1)*D + B + 2*(B+1)
  have hCB : B ≤ C := by unfold C; nlinarith
  refine ⟨min r δ,C,by positivity,hB.trans_le hCB,?_⟩
  intro x
  obtain ⟨F,hF,h₀,h₁⟩ := hf x
  refine ⟨F,⟨hF.1,fun a ha => hF.2 a (lt_min_iff.mp ha).2⟩,?_⟩
  intro z hz
  obtain ⟨⟨P,hP⟩,h₂⟩ := hv x z (lt_min_iff.mp hz).1
  refine ⟨P,?_,?_⟩
  · intro X hX w hw A hA ha
    exact (hP X hX w hw A hA ha).trans (by gcongr)
  intro v w hu hw A hA ha X Y hX
  have he {f : M → ℝ} (h : ContMDiff I₀ 𝓘(ℝ) ∞ f) :
      fderiv ℝ (base (I:=I₀) f x) 0 = mvfderiv I₀ f x := by
    ext U
    exact (central_jet h x U).1
  have hk := h₁ w hw A (2*((B+1)*A)) (min r δ) (min_le_right _ _)
    ((congrArg norm (he hw)).trans_le (ha x).1)
    (fun a haa => (hv x a (lt_min_iff.mp haa).1).2 w hw A hA ha) X hX
  have hm := mixed_error hu hw hδ hF hX hz (fun u h => h₀ u h X hX) hk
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

end MAKH.AB
