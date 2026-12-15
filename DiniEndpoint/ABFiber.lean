module

public import DiniEndpoint.ABControlled
public import MAKH.OrbitCentral

/-! Derivatives of the tangent comparison in a smooth orthonormal frame. -/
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

theorem fiber_jet (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame (I:=I₀) (x:=x) δ F)
    (z X Y : V) :
    Jet.d2 (endpoint (I:=I₀) (x:=x) v F) (0,z) (0,X) (0,Y) = Jet.d2 (base (I:=I₀) v x) z X Y := by
  let T := inr ℝ V V
  have h : endpoint (I:=I₀) (x:=x) v F ∘ T = base (I:=I₀) v x := funext (endpoint_zero hf.1 v)
  have hs : ContDiffAt ℝ 2 (endpoint (I:=I₀) (x:=x) v F) (T z) :=
    (endpoint_smooth hf hv 0 (by simpa using hδ) z).of_le (by simp)
  rw [← h,d2_linear T hs]
  rfl

theorem first_fiber (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hf : SmoothFrame (I:=I₀) (x:=x) δ F)
    (a : V) (ha : ‖a‖ < δ) (Y : V) :
    fderiv ℝ (endpoint (I:=I₀) (x:=x) v F) (a,0) (0,Y) = covector (I:=I₀) (x:=x) v F a Y := by
  let y := riemannianExp I₀ M x a
  let T := (F a : V →L[ℝ] TangentSpace I₀ y)
  let Z (b : V) := (a,b)
  have hz : HasFDerivAt Z (inr ℝ V V) 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) a 0).prodMk (hasFDerivAt_id _)
  have h₁ := ((endpoint_smooth hf hv a ha 0).differentiableAt (by simp)).hasFDerivAt.comp 0 hz
  have h₂ := ((base_smooth hv y).differentiable (by simp) (T 0)).hasFDerivAt.comp 0 T.hasFDerivAt
  have hh : fderiv ℝ (endpoint (I:=I₀) (x:=x) v F) (a,0) (0,Y) =
      fderiv ℝ (base (I:=I₀) v y) (T 0) (T Y) := DFunLike.congr_fun (h₁.unique h₂) Y
  rw [hh,map_zero,(central_jet hv y (T Y)).1]
  rfl

theorem covector_jet (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame (I:=I₀) (x:=x) δ F)
    (X Y : V) :
    fderiv ℝ (covector (I:=I₀) (x:=x) v F) 0 X Y = Jet.d2 (endpoint (I:=I₀) (x:=x) v F) 0 (X,0) (0,Y) := by
  have h₀ : ‖(0:V)‖ < δ := by simpa using hδ
  let T := inl ℝ V V
  have h₁ := ((covector_smooth hv hδ hf).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const Y (0:V) (𝕜:=ℝ))
  have he : ContDiffAt ℝ ∞ (endpoint (I:=I₀) (x:=x) v F) (T 0) := endpoint_smooth hf hv 0 h₀ _
  have h₂ := (((he.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp 0 T.hasFDerivAt).clm_apply
      (hasFDerivAt_const ((0:V),Y) (0:V) (𝕜:=ℝ))
  have eq := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds h₀)] with a ha
    exact (first_fiber hv hf a ha Y).symm))
  have heq := DFunLike.congr_fun eq X
  simp [T] at heq
  exact heq

theorem covector_split (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame (I:=I₀) (x:=x) δ F)
    (X : V) :
    fderiv ℝ (covector (I:=I₀) (x:=x) v F) 0 X X =
      hessian I₀ v x X X + Jet.d2 (endpoint (I:=I₀) (x:=x) v F) 0 (X,-X) (0,X) := by
  rw [covector_jet hv hδ hf,show (X,(0:V)) = (0,X)+(X,-X) by simp,map_add,
    _root_.add_apply,← (central_jet hv x X).2,← fiber_jet hv hδ hf]
  rfl


theorem mixed_error (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hw : ContMDiff I₀ 𝓘(ℝ) ∞ w)
    (hδ : 0 < δ) (hf : SmoothFrame (I:=I₀) (x:=x) δ F)
    {C : ℝ} (hX : ‖X‖ = 1) (hz : ‖z‖ < ρ)
    (hzero : ∀ φ : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      |Jet.d2 (endpoint (I:=I₀) (x:=x) φ F) 0 (X,-X) (0,X)| ≤
        ‖fderiv ℝ (base (I:=I₀) φ x) 0‖ * C)
    (herr : ∃ g : V →L[ℝ] ℝ, ∀ a : V, ‖a‖ < ρ → ∀ Y : V,
      |Jet.d2 (endpoint (I:=I₀) (x:=x) w F) (0,a) (X,-X) (0,Y) - g Y| ≤
        (2*A+G)*C*‖a‖*‖Y‖) :
    |(fderiv ℝ (covector (I:=I₀) (x:=x) v F) 0 X X - hessian I₀ v x X X) -
      Jet.d2 (endpoint (I:=I₀) (x:=x) w F) (0,z) (X,-X) (0,X)| ≤
      ‖fderiv ℝ (base (I:=I₀) (v-w) x) 0‖ * C + (2*A+G)*C*‖z‖ := by
  obtain ⟨g,hg⟩ := herr
  have h₀ := hg 0 (by simpa using (norm_nonneg _).trans_lt hz) X
  rw [norm_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at h₀
  have ha := hg z hz X
  rw [hX,mul_one,← h₀] at ha
  have hdiff : ContMDiff I₀ 𝓘(ℝ) ∞ (v-w) := hv.sub hw
  have h₁ := hzero (v-w) hdiff
  let f := endpoint (I:=I₀) (x:=x) v F
  let g' := endpoint (I:=I₀) (x:=x) w F
  have h₀' : ‖(0:V)‖ < δ := by simpa using hδ
  have hfv : ContDiffAt ℝ ∞ f 0 := endpoint_smooth hf hv 0 h₀' _
  have hfw : ContDiffAt ℝ ∞ g' 0 := endpoint_smooth hf hw 0 h₀' _
  have eq : fderiv ℝ (f-g') =ᶠ[𝓝 0] fderiv ℝ f - fderiv ℝ g' := by
    filter_upwards [(hfv.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),(hfw.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.sub
      (hy'.differentiableAt (by simp)).hasFDerivAt).fderiv
  have dd : Jet.d2 (endpoint (I:=I₀) (x:=x) (v-w) F) 0 = Jet.d2 f 0 - Jet.d2 g' 0 := by
    change Jet.d2 (f-g') 0 = _
    rw [Jet.d2,eq.fderiv_eq]
    exact (((hfv.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.sub
      ((hfw.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [dd,_root_.sub_apply,_root_.sub_apply] at h₁
  rw [covector_split hv hδ hf,add_sub_cancel_left]
  change |Jet.d2 f 0 _ _ - Jet.d2 g' _ _ _| ≤ _
  exact (abs_sub_le _ (Jet.d2 g' 0 (X,-X) (0,X)) _).trans
    (add_le_add h₁ (by rw [abs_sub_comm]; exact ha))

end MAKH.AB
