module

public import MAKH.PerronDirichlet
public import MAKH.FrozenChainPDE

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

/-- The matrix in the given real frame of a continuous bilinear form. -/
def coeff (e : d → V) (A : V →L[ℝ] V →L[ℝ] ℝ) : Matrix d d ℝ :=
  Matrix.of fun i j ↦ A (e i) (e j)

theorem poly_matrix (e : d → V) (p : V) (c : ℝ) (M : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ v w, A v w = A w v) (x : V) :
    hessian e (Jet.poly p c M A) x = coeff e A := by
  rw [hessian, Jet.poly_hessian _ _ _ _ hs]
  rfl

theorem hessian_smul (e : d → V) (q : V → ℝ) (b : ℝ) (x : V) :
    hessian e (b • q) x = b • hessian e q x := by
  unfold hessian
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := q),
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ q)]
  rfl

/-- Change coordinates and subtract a fixed quadratic. Both touching
directions are transported by the very same lifted test. -/
theorem rescale_test (e : d → V) (P : V → ℝ) (hP : ContDiff ℝ 2 P)
    (u : V → ℝ) (x : V) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (z : V) (q : V → ℝ) (hq : ContDiffAt ℝ 2 q z) :
    let W := fun y ↦ (u (x+r • y) - P (x+r • y))/b
    ∃ Q : V → ℝ, ContDiffAt ℝ 2 Q (x+r • z) ∧
      hessian e Q (x+r • z) = hessian e P (x+r • z) + (b/r^2) • hessian e q z ∧
      (IsLocalMax (W-q) z → IsLocalMax (u-Q) (x+r • z)) ∧
      (IsLocalMin (W-q) z → IsLocalMin (u-Q) (x+r • z)) := by
  intro W
  let S := fun y ↦ r⁻¹ • (y-x)
  let Q := P + b • (fun y ↦ q (S y))
  have hS : ContDiff ℝ 2 S := by unfold S; fun_prop
  have he : S (x+r • z) = z := by simp [S,inv_smul_smul₀ hr.ne']
  have hq' : ContDiffAt ℝ 2 q (S (x+r • z)) := he.symm ▸ hq
  have hc : ContDiffAt ℝ 2 (b • (fun y ↦ q (S y))) (x+r • z) :=
    (hq'.comp _ hS.contDiffAt).const_smul b
  have hm (y) : (u-Q) y = b * ((W-q) (S y)) := by
    have hInv : x+r • S y = y := by
      unfold S
      rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
    simp only [Pi.sub_apply, Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, W, hInv]
    field_simp
    ring
  have hlim := (hS.continuous.continuousAt (x := x + r • z)).tendsto
  rw [he] at hlim
  refine ⟨Q,hP.contDiffAt.add hc,?_,?_,?_⟩
  · unfold Q
    rw [hessian_add e (hP.contDiffAt) hc, hessian_smul]
    unfold S
    rw [hessian_zoom, show r⁻¹ • (x+r • z-x) = z from he, smul_smul, div_eq_mul_inv, inv_pow]
  · intro hmax
    filter_upwards [hlim.eventually hmax] with y hy
    rw [hm,hm,he]
    exact mul_le_mul_of_nonneg_left hy hb.le
  · intro hmin
    filter_upwards [hlim.eventually hmin] with y hy
    rw [hm,hm,he]
    exact mul_le_mul_of_nonneg_left hy hb.le

variable [Fintype d]

/-- Scalar normalization and shifting the frozen base point preserve both
ellipticity constants. -/
theorem rescale_operator (hG : Frozen.UnitOperator l L G) (P : Matrix d d ℝ)
    {a : ℝ} (ha : 0 < a) :
    Frozen.UnitOperator l L (fun M ↦ (G (P + a • M) - G P) / a) := by
  obtain ⟨_,hcont,hconc,hE⟩ := hG
  have hc : Continuous (fun M : Matrix d d ℝ ↦ P + a • M) :=
    ((continuous_id (X := Matrix d d ℝ)).const_smul a).const_add P
  refine ⟨by simp, ((hcont.comp hc).sub continuous_const).div_const _, ⟨convex_univ,?_⟩,?_⟩
  · intro X _ Y _ r t hr ht hrt
    have h := hconc.2 (mem_univ (P + a • X)) (mem_univ (P + a • Y)) hr ht hrt
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hrt,one_smul,smul_comm r a,
      smul_comm t a,← smul_add,smul_eq_mul,smul_eq_mul] at h
    change r * ((G (P + a • X) - G P) / a) + t * ((G (P + a • Y) - G P) / a) ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    apply (div_le_div_iff_of_pos_right ha).mpr
    linarith only [h, congrArg (fun s ↦ s * G P) hrt]
  · intro Q N hn
    have h := hE (P + a • Q) _ (hn.smul ha.le)
    rw [trace_smul,smul_eq_mul] at h
    dsimp only
    rw [smul_add,← add_assoc,← sub_div,sub_sub_sub_cancel_right]
    exact ⟨(le_div_iff₀ ha).mpr (by linarith only [h.1]),
      (div_le_iff₀ ha).mpr (by linarith only [h.2])⟩

/-- The regularity question at a *single* prescribed scale. No bounds on
the polynomial coefficients, differentiability or a family of scales occur
here. The operator and solution both vary after τ and ν have been fixed. -/
def Flatness (e : d → V) (l L τ ν : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, Frozen.UnitOperator l L G →
  ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
    IsSubsolution e G u → IsSupersolution e G u → (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
    ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ G (coeff e A) = 0 ∧
      ∀ y ∈ ball (0:V) τ, |u y - Jet.poly 0 c M A y| ≤ τ^ν * τ^2

theorem zoom_maps (x : V) {r : ℝ} (hr : 0 < r) :
    MapsTo (fun y ↦ x + r • y) (ball (0:V) 1) (ball x r) := by
  intro y hy
  have h : ‖y‖ < 1 := by simpa using hy
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr h

omit [Fintype d] in
/-- All viscosity tests of the normalized remainder, with the polynomial's
Hessian built into the new autonomous operator. -/
theorem zoom_solution {e : d → V}
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    {P : V → ℝ} (hP : ContDiff ℝ 2 P) {H : Matrix d d ℝ}
    (hH : ∀ z, hessian e P z = H) (hzero : G H = 0)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hin : ball x r ⊆ ball (0:V) 1)
    (hbound : ∀ y ∈ ball x r, |u y-P y| ≤ b) :
    let W := fun y ↦ (u (x+r • y) - P (x+r • y))/b
    let G' := fun M ↦ (G (H + (b/r^2) • M) - G H) / (b/r^2)
    ContinuousOn W (ball 0 1) ∧ IsSubsolution e G' W ∧ IsSupersolution e G' W ∧
    ∀ y ∈ ball (0:V) 1, |W y| ≤ 1 := by
  intro W G'
  have hT : MapsTo (fun y ↦ x+r • y) (ball (0:V) 1) (ball (0:V) 1) :=
    fun _ hy ↦ hin (zoom_maps x hr hy)
  have hcT : Continuous (fun y : V ↦ x+r • y) := by fun_prop
  refine ⟨((hc.sub hP.continuous.continuousOn).comp hcT.continuousOn hT).div_const _,?_,?_,?_⟩
  · intro z hz q hq hmax
    obtain ⟨Q,hQ,he,hmax',_⟩ := rescale_test e P hP u x hr hb z q hq
    have h := hs _ (hT hz) Q hQ (hmax' hmax)
    rw [he,hH] at h
    unfold G'
    rw [hzero,sub_zero]
    exact div_nonneg h (by positivity)
  · intro z hz q hq hmin
    obtain ⟨Q,hQ,he,_,hmin'⟩ := rescale_test e P hP u x hr hb z q hq
    have h := ht _ (hT hz) Q hQ (hmin' hmin)
    rw [he,hH] at h
    unfold G'
    rw [hzero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg h (by positivity)
  · intro z hz
    unfold W
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]
    exact hbound _ (zoom_maps x hr hz)

end MAKH.Perron
