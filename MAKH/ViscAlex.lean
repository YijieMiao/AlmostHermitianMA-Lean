module
public import MAKH.ViscTaylor
public import MAKH.PerronScale
public import MAKH.FrozenChainSpectrum
public import TauCeti.Analysis.Convex.Alexandrov

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Asymptotics Matrix
open scoped RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron

variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {x : E} {l L k : ℝ}

/-- The second jet in Alexandrov's sense for a semiconvex function. -/
theorem ae_jet [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2)) :
    ∀ᵐ x ∂μ, ∃ (D : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ),
      (∀ v w, B v w = B w v) ∧
      (f - Jet.poly x (f x) D B) =o[𝓝 x] fun y => ‖y-x‖^2 := by
  let u := fun y => f y + k * ‖y‖^2
  filter_upwards [h.ae_existsUnique_isPositive_isLittleO (μ:=μ)] with x hx
  obtain ⟨A,⟨ha,he⟩,_⟩ := (hx (mem_univ x)).2
  let D := innerSL ℝ (gradient u x) - (2*k) • innerSL ℝ x
  let B := (innerSL ℝ).comp A - (2*k) • innerSL ℝ
  refine ⟨D,B,?_,?_⟩
  · intro v w
    change ⟪A v,w⟫ - (2*k)*⟪v,w⟫ = ⟪A w,v⟫ - (2*k)*⟪w,v⟫
    rw [show ⟪A v,w⟫ = ⟪v,A w⟫ from ha.isSymmetric v w,real_inner_comm v (A w), real_inner_comm v w]
  · have heq : f - Jet.poly x (f x) D B = fun y =>
        u y - u x - ⟪gradient u x,y-x⟫ - ⟪A (y-x),y-x⟫/2 := by
      funext y
      have hn := norm_add_sq_real x (y-x)
      rw [add_sub_cancel] at hn
      change f y - (f x + (⟪gradient u x,y-x⟫ - 2*k*⟪x,y-x⟫) +
        (⟪A (y-x),y-x⟫ - 2*k*⟪y-x,y-x⟫)/2) =
          f y + k*‖y‖^2 - (f x + k*‖x‖^2) - ⟪gradient u x,y-x⟫ - ⟪A (y-x),y-x⟫/2
      rw [real_inner_self_eq_norm_sq,hn]
      ring
    rw [heq]
    exact he

variable [Fintype d] [DecidableEq d]

def UpperAt (e : d → E) (l L : ℝ) (f : E → ℝ) (x : E) : Prop :=
  ∀ q : E → ℝ, ContDiffAt ℝ 2 q x → IsLocalMax (f-q) x → PucciUpper l L (hessian e q x)

theorem pucci_jet (e : OrthonormalBasis d ℝ E)
    (hu : UpperAt e l L f x)
    {D : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ v w, B v w = B w v)
    (he : (f - Jet.poly x (f x) D B) =o[𝓝 x] fun y => ‖y-x‖^2) :
    PucciUpper l L (coeff e B) := by
  let P := Jet.poly x (f x) D B
  have hp : ContDiffAt ℝ 2 P x := by unfold P Jet.poly;fun_prop
  intro M N hm hn hmn
  let g := fun t : ℝ => L * (M + (2*t) • (1 : Matrix d d ℝ)).trace - l*N.trace
  have hg : Continuous g := by unfold g;fun_prop
  suffices 0 ≤ g 0 by simpa [g] using this
  refine ge_of_tendsto (hg.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hq := (quad_smooth x t).contDiffAt (x:=x)
  have hm' : IsLocalMax (f-(P+quad x t)) x := by
    filter_upwards [he.bound ht0] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg ‖y-x‖),Real.norm_eq_abs] at hy
    change f y - (P y + t*‖y-x‖^2) ≤ f x - (P x + t*‖x-x‖^2)
    rw [show P x = f x from by simp [P, Jet.poly],sub_self,norm_zero]
    have h' : f y - P y ≤ t*‖y-x‖^2 := (le_abs_self _).trans hy
    linarith
  have H := hu (P+quad x t) (hp.add hq) hm'
  rw [hessian_add _ hp hq,quad_hessian,show hessian e P x = _ from poly_matrix e x (f x) D B hs x] at H
  exact H _ _ (hm.add (PosSemidef.one.smul (by positivity : 0 ≤ 2*t))) hn (by rw [hmn];abel)

open scoped MatrixOrder Matrix.Norms.L2Operator
theorem ae_contraction [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : OrthonormalBasis d ℝ E)
    (hf : Continuous f) (hL : l ≤ L) (h : ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2)) :
    ∀ᵐ x ∂μ, UpperAt e l L f x → ∃ (A : Matrix d d ℝ) (a : ℝ),
      l • (1 : Matrix d d ℝ) ≤ A ∧ A ≤ L • (1 : Matrix d d ℝ) ∧ 0 ≤ a ∧
      Tendsto (fun t => (A * hessian e (avg μ f t) x).trace) (𝓝[>] 0) (𝓝 a) := by
  filter_upwards [ae_jet μ h] with x hx
  intro hu
  obtain ⟨D,B,hs,he⟩ := hx
  have hh : (coeff e B).IsHermitian := by
    ext i j
    rw [conjTranspose_apply,star_trivial]
    exact hs _ _
  obtain ⟨A,ha,hb,hc⟩ := (pucciUpper_iff hL hh).mp (pucci_jet e hu hs he)
  refine ⟨A,_,ha,hb,hc,?_⟩
  let F := fun B : E →L[ℝ] E →L[ℝ] ℝ => (A * coeff e B).trace
  have hF : Continuous F := by
    unfold F Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply,coeff,Matrix.of_apply]
    fun_prop
  exact hF.continuousAt.tendsto.comp (d2_of_expansion μ hf hs he)

end MAKH.Regularize
