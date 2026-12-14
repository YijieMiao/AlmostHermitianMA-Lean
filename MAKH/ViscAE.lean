module

public import MAKH.ViscAlex

@[expose] public section

/-!
# Almost-everywhere equality on the viscosity level set

A one-sided estimate for second differences yields a semiconcave
potential. At each Alexandrov point, testing from both sides shows
the equation, while the same expansion identifies every directional
second difference. There is a single exceptional set for all directions.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Asymptotics Matrix
open scoped RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron

variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x : E} {l L K r : ℝ}

/-- On each segment take the maximum excess over the affine interpolant.
Writing the maximizer as the midpoint of one endpoint and a second
point of the segment gives the desired bound on the maximum. -/
theorem convex_of_mid {s : Set E} (h : Convex ℝ s) (hc : ContinuousOn u s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, 2 * u ((1/2:ℝ) • x + (1/2:ℝ) • y) ≤ u x + u y) :
    ConvexOn ℝ s u := by
  refine ⟨h,?_⟩
  intro x hx y hy a b ha hb hab
  let p := fun t : ℝ ↦ (1-t) • x + t • y
  let g := fun t : ℝ ↦ u (p t) - ((1-t)*u x+t*u y)
  have hp : MapsTo p (Icc (0:ℝ) 1) s := fun t ht ↦
    h hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hp' : Continuous p := by unfold p; fun_prop
  have hg : ContinuousOn g (Icc (0:ℝ) 1) :=
    (hc.comp hp'.continuousOn hp).sub (by fun_prop)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
  have hm' (i j : ℝ) (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1)
      (he : i+j = 2*t) : 2 * g t ≤ g i + g j := by
    have hh := hm _ (hp hi) _ (hp hj)
    have heq : (1/2:ℝ) • p i + (1/2:ℝ) • p j = p t := by
      unfold p
      rw [show j = 2*t-i by linarith]
      module
    rw [heq] at hh
    unfold g
    rw [show j = 2*t-i by linarith] at hh ⊢
    linarith
  have ht' : g t ≤ 0 := by
    rcases le_total (2*t) 1 with hle | hge
    · have h₂ : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],hle⟩
      have H := hm' 0 _ (by simp) h₂ (zero_add _)
      rw [show g 0 = 0 by simp [g,p]] at H
      linarith [show g (2*t) ≤ g t from hmax h₂]
    · have h₂ : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
      have H := hm' 1 _ (by simp) h₂ (by ring)
      rw [show g 1 = 0 by simp [g,p]] at H
      linarith [show g (2*t-1) ≤ g t from hmax h₂]
  have hb' := (hmax (show b ∈ Icc (0:ℝ) 1 from ⟨hb,by linarith⟩)).trans ht'
  simpa only [g,p,show 1-b = a by linarith,smul_eq_mul,sub_nonpos] using hb'

/-- A centered second-difference inequality implies convexity after
subtracting the potential from a quadratic with the exact factor 1/2. -/
theorem convex_corrected (hc : ContinuousOn u (ball (0:E) r))
    (hk : ∀ x ∈ ball (0:E) r, ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ r →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2) :
    ConvexOn ℝ (ball (0:E) r) (fun x ↦ K/2 * ‖x‖^2 - u x) := by
  refine convex_of_mid (convex_ball _ _) ((by fun_prop : ContinuousOn
    (fun x : E ↦ K/2 * ‖x‖^2) (ball (0:E) r)).sub hc) ?_
  intro a ha b hb
  let x := (1/2:ℝ) • a + (1/2:ℝ) • b
  let y := (1/2:ℝ) • a - (1/2:ℝ) • b
  have hx : x ∈ ball (0:E) r := (convex_ball _ _) ha hb (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hy : ‖y‖ < r := by
    refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [mem_ball_zero_iff.mp ha,mem_ball_zero_iff.mp hb]
  have H : u (x+y) + u (x-y) - 2*u x ≤ K*‖y‖^2 := by
    by_cases h : y = 0
    · simp [h,two_mul]
    have ht := hk x hx (‖y‖⁻¹ • y) (norm_smul_inv_norm (𝕜 := ℝ) h) ‖y‖
      (by rw [abs_of_nonneg (norm_nonneg _)]; exact hy.le)
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)] at ht
  change 2 * (K/2 * ‖x‖^2 - u x) ≤ _ + _
  conv => rhs; rw [show a = x+y by unfold x y; module,show b = x-y by unfold x y; module]
  rw [norm_add_sq_real x y,norm_sub_sq_real x y]
  linarith

/-- Alexandrov expansion on the ball, with a symmetric bilinear form. -/
theorem ae_expansion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hc : ContinuousOn u (ball (0:E) r))
    (hk : ∀ x ∈ ball (0:E) r, ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ r →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2) :
    ∀ᵐ x ∂μ, x ∈ ball (0:E) r → ∃ (D : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ),
      (∀ v w, B v w = B w v) ∧
      (u - Jet.poly x (u x) D B) =o[𝓝 x] fun y ↦ ‖y-x‖^2 := by
  let f := fun y ↦ K/2 * ‖y‖^2 - u y
  filter_upwards [(convex_corrected hc hk).ae_existsUnique_isPositive_isLittleO (μ:=μ)] with x hx
  intro hx'
  obtain ⟨A,⟨ha,he⟩,_⟩ := (hx hx').2
  let D := K • innerSL ℝ x - innerSL ℝ (gradient f x)
  let B := K • innerSL ℝ - (innerSL ℝ).comp A
  refine ⟨D,B,?_,?_⟩
  · intro v w
    change K*⟪v,w⟫ - ⟪A v,w⟫ = K*⟪w,v⟫ - ⟪A w,v⟫
    rw [show ⟪A v,w⟫ = ⟪v,A w⟫ from ha.isSymmetric v w,real_inner_comm v (A w),real_inner_comm v w]
  · have heq : u - Jet.poly x (u x) D B = -(fun y ↦
        f y - f x - ⟪gradient f x,y-x⟫ - ⟪A (y-x),y-x⟫/2) := by
      funext y
      have hn := norm_add_sq_real x (y-x)
      rw [add_sub_cancel] at hn
      change u y - (u x + (K*⟪x,y-x⟫ - ⟪gradient f x,y-x⟫) +
        (K*⟪y-x,y-x⟫ - ⟪A (y-x),y-x⟫)/2) =
        -(K/2*‖y‖^2-u y - (K/2*‖x‖^2-u x) - ⟪gradient f x,y-x⟫ - ⟪A (y-x),y-x⟫/2)
      rw [real_inner_self_eq_norm_sq,hn]
      ring
    rw [heq]
    exact he.neg_left

/-- The Peano remainder is negligible along either ray. -/
theorem central_jet_limit {D : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (he : (u - Jet.poly x (u x) D B) =o[𝓝 x] fun y ↦ ‖y-x‖^2)
    (v : E) (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ ↦ (t^2)⁻¹ * (u (x+t • v)+u (x-t • v)-2*u x)) (𝓝[>] 0) (𝓝 (B v v)) := by
  let P := Jet.poly x (u x) D B
  let R := fun y ↦ (u y - P y) / ‖y-x‖^2
  have hR : Tendsto R (𝓝 x) (𝓝 0) := he.tendsto_div_nhds_zero
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (hid.smul_const v)
  have hm : Tendsto (fun t : ℝ ↦ x-t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (hid.smul_const v)
  have hl := ((hR.comp hp).add (hR.comp hm)).add_const (B v v)
  rw [zero_add,zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  simp only [Function.comp_apply,R,P,Jet.poly,add_sub_cancel_left,
    show x - t • v - x = -(t • v) by abel, map_neg,map_smul,smul_apply,neg_apply,smul_eq_mul,
    norm_neg,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

variable [Fintype d] [DecidableEq d]

/-- A second-order expansion at a viscosity solution point has a
Hessian on the zero level set. Only continuity of G is needed. -/
theorem jet_equation (e : OrthonormalBasis d ℝ E)
    {G : Matrix d d ℝ → ℝ} (hG : Continuous G)
    (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) (hx : x ∈ ball (0:E) 1)
    {D : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ∀ v w, B v w = B w v)
    (he : (u - Jet.poly x (u x) D B) =o[𝓝 x] fun y ↦ ‖y-x‖^2) :
    G (coeff e B) = 0 := by
  let P := Jet.poly x (u x) D B
  have hp : ContDiffAt ℝ 2 P x := by unfold P Jet.poly; fun_prop
  let g := fun t : ℝ ↦ G (coeff e B + (2*t) • (1 : Matrix d d ℝ))
  have hg : Continuous g := by unfold g; fun_prop
  have hp' : P x = u x := by simp [P,Jet.poly]
  have hQ (t : ℝ) : G (hessian e (P+quad x t) x) = g t := by
    rw [hessian_add _ hp (quad_smooth x t).contDiffAt,quad_hessian,
      show hessian e P x = _ from poly_matrix e x (u x) D B hb x]
  suffices g 0 = 0 by simpa [g] using this
  apply le_antisymm
  · have hh : Tendsto (fun t : ℝ ↦ g (-t)) (𝓝[>] 0) (𝓝 (g 0)) := by
      simpa [Function.comp_def] using (hg.comp continuous_neg).continuousAt.continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    refine le_of_tendsto hh ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [← hQ]
    apply ht x hx _ (hp.add (quad_smooth x (-t)).contDiffAt)
    filter_upwards [he.bound (show 0 < t from ht')] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg ‖y-x‖),Real.norm_eq_abs] at hy
    change u x - (P x + -t*‖x-x‖^2) ≤ u y - (P y + -t*‖y-x‖^2)
    rw [hp',sub_self,norm_zero]
    have h' : -(t*‖y-x‖^2) ≤ u y - P y := (abs_le.mp hy).1
    linarith
  · refine ge_of_tendsto (hg.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [← hQ]
    apply hs x hx _ (hp.add (quad_smooth x t).contDiffAt)
    filter_upwards [he.bound (show 0 < t from ht')] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg ‖y-x‖),Real.norm_eq_abs] at hy
    change u y - (P y + t*‖y-x‖^2) ≤ u x - (P x + t*‖x-x‖^2)
    rw [hp',sub_self,norm_zero]
    have h' : u y - P y ≤ t*‖y-x‖^2 := (abs_le.mp hy).2
    linarith

local notation "V" => EuclideanSpace ℝ d
local notation "e₀" => EuclideanSpace.basisFun d ℝ

/-- A single full-measure set suffices for the symmetric matrix, the
equation and all two-sided directional second differences. -/
theorem ae_level {G : Matrix d d ℝ → ℝ} {u : V → ℝ}
    (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1))
    (hs : IsSubsolution e₀ G u) (ht : IsSupersolution e₀ G u)
    (hk : ∀ x ∈ ball (0:V) (1/8), ∀ v : V, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ 1/8 →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2) :
    ∀ᵐ x ∂volume, x ∈ ball 0 (1/8) → ∃ B : V →L[ℝ] V →L[ℝ] ℝ,
      (∀ v w, B v w = B w v) ∧ G (coeff e₀ B) = 0 ∧
      ∀ v, ‖v‖ = 1 → Tendsto (fun t : ℝ ↦
        (t^2)⁻¹ * (u (x+t • v)+u (x-t • v)-2*u x)) (𝓝[>] 0) (𝓝 (B v v)) := by
  have hsub : ball (0:V) (1/8) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  filter_upwards [ae_expansion volume (hc.mono hsub) hk] with x hx
  intro hx'
  obtain ⟨D,B,hb,he⟩ := hx hx'
  exact ⟨B,hb,jet_equation e₀ hG.2.1 hs ht (hsub hx') hb he,central_jet_limit he⟩

end MAKH.Regularize
