module

public import MAKH.CTWWedge

@[expose] public section

/-! The actual volume ratio in a fixed potential direction. It is defined
for every real parameter, including nonpositive and singular forms. -/

noncomputable section

open Bundle Module Filter Set Topology Matrix
open scoped Manifold ContDiff ComplexOrder RealInnerProductSpace

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private theorem real_ratio (hd : finrank ℝ E = 2*n)
    (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X) (A B : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hb : ∀ X Y, B X Y = -B Y X) (htb : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpb : ∀ X, X ≠ 0 → 0 < B X (j X)) :
    ∃! a : ℝ, realWedge A ha ^ n = a • realWedge B hb ^ n := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj B hb htb hpb
  have ho := frameJ_orthogonal j hjj B hb T hT
  obtain ⟨e, he⟩ := exists_adapted _ (frameJ_sq j hjj T) ho hd
  have hu : frameMatrix j B T e = 1 := by
    rw [frameMatrix, pull_metric j B htb T hT, fundamental_matrix _ ho e he]
  let d := (frameMatrix j A T e).det
  have hi : d.im = 0 := by
    have h : star d = d := by
      unfold d
      rw [← det_conjTranspose, (frameMatrix_hermitian j hjj A ha ht T e).eq]
    have hx := congrArg Complex.im h
    rw [Complex.star_def,Complex.conj_im] at hx
    linarith only [hx]
  have hiff (a : ℝ) : realWedge A ha ^ n = a • realWedge B hb ^ n ↔ d = (a : ℂ) := by
    rw [visc_realWedge_equation j hjj A ha ht T e he B hb htb,hu,det_one,mul_one]
  exact ⟨d.re,(hiff _).mpr (Complex.ext rfl hi),fun a h =>
    (congrArg Complex.re ((hiff _).mp h)).symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {η f : M → ℝ} {V : ℝ → M → ℝ}

/-- Top-form equation for the scalar density along the line. -/
def VolumePath (n : ℕ) (hw : IsPositiveForm J ωg) (η : M → ℝ) (V : ℝ → M → ℝ) : Prop :=
  ∀ (t : ℝ) (p : M), realWedge (atCenter ωg p +
    t • direction (inFrame J p) (localPotential E η p) (chartAt E p p))
    (line_skew (center_skew hw p) (direction_skew _ _ _) t) ^ n =
    V t p • realWedge (atCenter ωg p) (center_skew hw p) ^ n

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem exists_unique_volumePath (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (η : M → ℝ) : ∃! V : ℝ → M → ℝ, VolumePath n hω η V := by
  have he (t : ℝ) (p : M) := by
    have hj := frame_square hJ p (mem_extChartAt_target p)
    exact real_ratio hd _ hj (atCenter ωg p +
      t • direction (inFrame J p) (localPotential E η p) (chartAt E p p))
      (atCenter ωg p) (line_skew (center_skew hω p) (direction_skew _ _ _) t)
      (fun X Y => by
        simp only [_root_.add_apply, _root_.smul_apply]
        exact congrArg₂ (· + ·) (center_type hω p X Y)
          (congrArg (t • ·) (direction_type (localPotential E η p) hj X Y)))
      (center_skew hω p) (center_type hω p) (center_positive hω p)
  choose v hv using fun t p => (he t p).exists
  exact ⟨v,hv,fun w hw => funext fun t => funext fun p => (he t p).unique (hw t p) (hv t p)⟩

theorem volumePath_zero (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hv : VolumePath n hw η V) (p : M) : V 0 p = 1 := by
  have hne := realWedge_power_ne_zero hd _ (frame_square hJ p (mem_extChartAt_target p))
    _ (center_skew hw p) (center_type hw p) (center_positive hw p)
  have he : ∀ (A B : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
      (hb : ∀ X Y, B X Y = -B Y X), A = B → realWedge A ha = realWedge B hb := by
    rintro A B ha hb rfl
    rfl
  have h := hv 0 p
  have heq := he (atCenter ωg p + (0 : ℝ) •
    direction (inFrame J p) (localPotential E η p) (chartAt E p p)) (atCenter ωg p)
    (line_skew (center_skew hw p) (direction_skew _ _ _) 0) (center_skew hw p) (by
      ext X Y
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,zero_mul,add_zero])
  rw [heq] at h
  apply smul_left_injective ℝ hne
  dsimp only
  rw [one_smul]
  exact h.symm

theorem volumePath_deriv (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hv : VolumePath n hw η V) (hc : Canonical n hw η f) (p : M) :
    HasDerivAt (fun t => V t p) (f p) 0 := by
  have hne := realWedge_power_ne_zero hd _ (frame_square hJ p (mem_extChartAt_target p))
    _ (center_skew hw p) (center_type hw p) (center_positive hw p)
  obtain ⟨q,hq,he⟩ := hc p
  have hh : (fun t => V t p) =ᶠ[𝓝 0] fun t => Real.exp (q t) :=
    he.mono fun t ht => smul_left_injective ℝ hne ((hv t p).symm.trans ht)
  have h0 := hh.self_of_nhds.symm.trans (volumePath_zero hd hJ hv p)
  have hx := hq.exp
  rw [show Real.exp (q 0) = 1 from h0, one_mul] at hx
  exact hx.congr_of_eventuallyEq hh

theorem volumePath_chart (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η)
    (hv : VolumePath n hw η V) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) (t : ℝ) :
    realWedge (inFrameForm ωg p z + t • direction (inFrame J p) (localPotential E η p) z)
      (line_skew (form_skew hw p z) (direction_skew _ _ _) t) ^ n =
      V t ((extChartAt 𝓘(ℝ,E) p).symm z) • realWedge (inFrameForm ωg p z)
        (form_skew hw p z) ^ n := by
  let q := (extChartAt 𝓘(ℝ,E) p).symm z
  have hq := mem_chart_source E q
  refine realWedge_pull_smul _ _ _ _ _ _ _ _ (fderiv ℝ (changeChart E p q) z)
    ?_ (change_form p q hz hq ωg) (hv t q)
  intro X Y
  have hc := change_potential p q hz hq hu hJ ωg X Y
  rw [localForm_apply,localForm_apply,change_form p q hz hq ωg] at hc
  have hd := add_left_cancel hc
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, direction_apply]
  rw [change_form p q hz hq ωg,hd]
  rfl

end MAKH.CTW
