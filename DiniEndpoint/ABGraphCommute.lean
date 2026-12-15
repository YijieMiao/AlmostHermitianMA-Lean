module
public import DiniEndpoint.ABLiftCommute
public import DiniEndpoint.ABDetLiftFirst
public import DiniEndpoint.ABLiftPatch

/-! The fibre Taylor identity for the linearization in a diagonal gauge. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u v : M → ℝ} {x : M} {C P κ A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

namespace DiagonalGauge
variable (Q : DiagonalGauge n J ωg u F x)


open MAKH.AB.Lift
variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {e : OrbitCenter.Frame (I:=𝓘(ℝ,E)) x} {r : ℝ}

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem L_time {f : ℝ × Tx → ℝ} (h : ContDiffAt ℝ ∞ f (0,0)) :
    HasDerivAt (fun t => Q.L (fun a => f (t,a))) (Q.L (fun a => along (1,0) f (0,a))) 0 := by
  unfold L
  refine HasDerivAt.fun_sum (u:=Finset.univ) ?_
  intro i _
  exact (((((partials h (Q.col i)).2.add (partials h (J x (Q.col i))).2).add
    (partials h (TwoPoint.raw J x (Q.col i) (Q.col i))).1).div_const 2).const_mul _)

theorem lift_time (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hr : 0 < r) (he : SmoothFrame r e)
    (T : Tx →L[ℝ] Tx) (z : Tx) :
    HasDerivAt (fun t : ℝ => Q.lift (t • T) (endpoint (I:=I₀) (x:=x) v e) (t • z))
      (Q.L (fun a => covector (I:=I₀) (x:=x) v e a (z + T a))) 0 := by
  let f := fun p : ℝ × Tx => endpoint (I:=I₀) (x:=x) v e (p.2,p.1 • (z+T p.2))
  have hd : ContDiffAt ℝ ∞ f (0,0) := by
    apply ContDiffAt.comp _ (g:=endpoint (I:=I₀) (x:=x) v e)
      (f:=fun p : ℝ × Tx => (p.2,p.1 • (z+T p.2)))
    · exact endpoint_smooth he hv 0 (by simpa using hr) _
    · fun_prop
  have hh : (fun a => along (1,(0:Tx)) f (0,a)) =ᶠ[𝓝 0]
      (fun a => covector (I:=I₀) (x:=x) v e a (z + T a)) := by
    filter_upwards [Metric.ball_mem_nhds (0:Tx) hr] with a ha
    have ha' := mem_ball_zero_iff.mp ha
    have ht : HasDerivAt (fun t : ℝ => (a,t • (z+T a))) (0,z+T a) 0 :=
      (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const (z+T a))
    have h₁ := ((endpoint_smooth he hv a ha' 0).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
    have ha₀ : ContDiffAt ℝ ∞ f (0,a) := by
      apply ContDiffAt.comp _ (g:=endpoint (I:=I₀) (x:=x) v e)
        (f:=fun p : ℝ × Tx => (p.2,p.1 • (z+T p.2)))
      · exact endpoint_smooth he hv a ha' _
      · fun_prop
    have h₂ := (ha₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) a))
    exact (h₂.unique h₁).trans (first_fiber hv he a ha' _)
  rw [← Q.L_congr hh]
  apply (Q.L_time hd).congr_of_eventuallyEq
  filter_upwards with t
  simp only [lift, f,smul_add,smul_apply]

end DiagonalGauge
end MAKH.AB
