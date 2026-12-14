module

public import MAKH.ViscInteriorAlgebra
public import MAKH.ViscInteriorRadial

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {f u P : V → ℝ} {x y : V}

private theorem initial_variation (hf : ContDiffAt ℝ 2 f x)
    (hp : ContDiffAt ℝ 2 P (x-y))
    (hm : IsLocalMax (fun p : V × V => f p.1 - u p.2 - P (p.1-p.2)) (x,y))
    (v : V) : Jet.d2 f x v v ≤ Jet.d2 P (x-y) v v := by
  let I := ContinuousLinearMap.id ℝ V
  let R := fun t => P ((x-y) + I (t-x))
  have hr : ContDiffAt ℝ 2 R x := by
    change ContDiffAt ℝ 2 (P ∘ fun t => (x-y)+I (t-x)) x
    exact (show ContDiffAt ℝ 2 P ((x-y) + I (x-x)) by simpa using hp).comp (f := fun t => (x-y)+I (t-x)) x (by fun_prop)
  have hl : IsLocalMin (R-f) x := by
    have ht : Tendsto (fun t => (t,y)) (𝓝 x) (𝓝 (x,y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hm] with t h
    change f t - u y - P (t-y) ≤ f x - u y - P (x-y) at h
    simp only [Pi.sub_apply,R,I,ContinuousLinearMap.id_apply,sub_self,add_zero,
      show x-y+(t-x) = t-y by abel]
    linarith only [h]
  have h : 0 ≤ Jet.d2 (R-f) x v v := by
    simpa [Chart.realHessian,Jet.d2] using! Chart.realHessian_nonneg 0 (hr.sub hf) hl v
  rw [d2_sub hr hf,d2_affine (x-y) x I hp] at h
  exact sub_nonneg.mp h

/-- Construct a lower test at y for the possibly nonsmooth function u.
The single test controls all second variations, including the synchronous
and opposite variations of the two endpoints. -/
theorem moving_endpoint [FiniteDimensional ℝ V] (hf : ContDiffAt ℝ 2 f x)
    (hp : ContDiffAt ℝ 2 P (x-y))
    (hm : IsLocalMax (fun p : V × V => f p.1 - u p.2 - P (p.1-p.2)) (x,y)) :
    ∃ q : V → ℝ, ContDiffAt ℝ 2 q y ∧ IsLocalMin (u-q) y ∧
      ∀ v a : V, Jet.d2 f x a a - Jet.d2 P (x-y) (a-v) (a-v) - ‖a‖^2 ≤
        Jet.d2 q y v v := by
  obtain ⟨M,hM⟩ := maximize_variation (Jet.d2 f x) (Jet.d2 P (x-y))
    (hf.isSymmSndFDerivAt (by simp)) (hp.isSymmSndFDerivAt (by simp))
    (initial_variation hf hp hm)
  let N := M - ContinuousLinearMap.id ℝ V
  let F := f - Perron.quad x (1/2)
  let X := fun t => x + M (t-y)
  let Y := fun t => x-y + N (t-y)
  let q := (F ∘ X) - (P ∘ Y)
  have hx : X y = x := by simp [X]
  have hy : Y y = x-y := by simp [Y]
  have he (t : V) : Y t = X t - t := by
    simp only [X,Y,N,_root_.sub_apply,ContinuousLinearMap.id_apply]
    abel
  have hF : ContDiffAt ℝ 2 F x := hf.sub (Perron.quad_smooth _ _).contDiffAt
  have hFX : ContDiffAt ℝ 2 (F ∘ X) y :=
    (show ContDiffAt ℝ 2 F (X y) by rwa [hx]).comp _ (by unfold X;fun_prop)
  have hPY : ContDiffAt ℝ 2 (P ∘ Y) y :=
    (show ContDiffAt ℝ 2 P (Y y) by rwa [hy]).comp _ (by unfold Y;fun_prop)
  refine ⟨q,hFX.sub hPY,?_,?_⟩
  · have ht : Tendsto (fun t => (X t,t)) (𝓝 y) (𝓝 (x,y)) := by
      have hc : Continuous (fun t => (X t,t)) := by unfold X;fun_prop
      simpa only [hx] using (hc.continuousAt (x := y)).tendsto
    filter_upwards [ht.eventually hm] with t h
    change f (X t) - u t - P (X t-t) ≤ f x - u y - P (x-y) at h
    simp only [Pi.sub_apply,q,Function.comp_apply,F,Perron.quad,hx,hy,he t,
      sub_self,norm_zero]
    linarith only [h,sq_nonneg ‖X t-x‖]
  · intro v a
    unfold q
    rw [d2_sub hFX hPY]
    change _ ≤ Jet.d2 (fun t => F (x+M (t-y))) y v v -
      Jet.d2 (fun t => P (x-y+N (t-y))) y v v
    rw [d2_affine x y M hF,d2_affine (x-y) y N hp,
      d2_sub hf (Perron.quad_smooth _ _).contDiffAt,d2_quad]
    change _ ≤ Jet.d2 f x (M v) (M v) - 2*(1/2)*‖M v‖^2 -
      Jet.d2 P (x-y) (M v-v) (M v-v)
    linarith only [hM v a]

end MAKH.ViscInterior
