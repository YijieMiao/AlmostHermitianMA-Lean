module
public import DiniEndpoint.ABDriftIn

/-! The directions and the two zeroth-order cancellations for the
double exponential in unitary coordinates. -/
@[expose] public section
noncomputable section
open Filter Topology Metric Set ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB.Lift
open OrbitCenter Profile
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ K : ℝ} {G : V × V → V} {b : V → V →L[ℝ] V →L[ℝ] V}
local notation "B" => V →L[ℝ] V →L[ℝ] V
local notation "Z" => V × V

def swapJet (G : V × V → V) : B :=
  let H := fderiv ℝ (fderiv ℝ G) 0
  H.bilinearComp (inl ℝ V V) (inr ℝ V V) - H.bilinearComp (inr ℝ V V) (inl ℝ V V)

def dir (G : V × V → V) (z : V) : V →L[ℝ] V × V :=
  (ContinuousLinearMap.id ℝ V).prod (swapJet G z)

def left (G : V × V → V) (z : V) : V →L[ℝ] V :=
  (fderiv ℝ G (0,z)).comp (dir G z)

def right (G : V × V → V) (z : V) : V →L[ℝ] V :=
  (fderiv ℝ G (z,0)).comp (inr ℝ V V)

def gap (G : V × V → V) (z : V) := left G z - right G z

def accel (G : V × V → V) (z : V) : B :=
  (fderiv ℝ (fderiv ℝ G) (0,z)).bilinearComp (dir G z) (dir G z) -
  (fderiv ℝ (fderiv ℝ G) (z,0)).bilinearComp (inr ℝ V V) (inr ℝ V V)

def drift (G : V × V → V) (b : V → V →L[ℝ] V →L[ℝ] V) (z : V) : B :=
  (compL ℝ V V V (left G z)).comp (b 0) - (compL ℝ V V V (right G z)).comp (b z)

theorem axis (hg : RegularChange G ρ K) (hr : 0 < ρ) (v : V) :
    fderiv ℝ G 0 (v,0) = v ∧ fderiv ℝ G 0 (0,v) = v := by
  obtain ⟨h₁,h₂⟩ := axes hg (v:=0) (by simpa using hr) v v
  refine ⟨?_,h₁⟩
  rw [show (v,(0:V)) = (v,-v) + (0,v) by simp,map_add,h₂,zero_add]
  exact h₁

theorem vanish (hg : RegularChange G ρ K) (hr : 0 < ρ) (b : V → V →L[ℝ] V →L[ℝ] V) :
    gap G 0 = 0 ∧ accel G 0 = 0 ∧ drift G b 0 = 0 := by
  have h0 : left G 0 = right G 0 := by
    ext X
    simp only [left,right,comp_apply,dir,ContinuousLinearMap.prod_apply,id_apply,map_zero,zero_apply,inr_apply]
    exact (axis hg hr X).1.trans (axis hg hr X).2.symm
  refine ⟨sub_eq_zero.mpr h0,?_,by simp [drift,h0]⟩
  have hD (T : V →L[ℝ] V × V) (ht : ∀ v, ‖v‖ < ρ → G (T v) = v) (X Y : V) :
      fderiv ℝ (fderiv ℝ G) 0 (T X) (T Y) = 0 := by
    have he : G ∘ T =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0:V) hr] with v hv using ht v (mem_ball_zero_iff.mp hv)
    have hh : ContDiffAt ℝ ∞ G (T 0) := by
      rw [map_zero]; exact (hg.2 0 (by simpa using hr)).1
    have hd : (fun z => fderiv ℝ G (T z) (T Y)) =ᶠ[𝓝 0] fun _ => Y := by
      filter_upwards [T.continuous.continuousAt.eventually ((hh.of_le (m:=1) (by simp)).eventually (by simp)),
        he.fderiv (𝕜:=ℝ)] with z hz hez
      rw [fderiv_comp _ (hz.differentiableAt (by simp)) T.differentiableAt,
        T.fderiv,fderiv_id] at hez
      exact DFunLike.congr_fun hez Y
    have ht' := ((((hh.fderiv_right (m:=1) (by simp)).differentiableAt_one.hasFDerivAt).comp
      0 T.hasFDerivAt).clm_apply (hasFDerivAt_const (T Y) 0))
    have hy := DFunLike.congr_fun (ht'.unique
      ((hasFDerivAt_const Y 0).congr_of_eventuallyEq hd)) X
    simpa using hy
  ext X Y
  have hd : dir G 0 = inl ℝ V V := by ext z <;> simp [dir]
  simp only [accel,sub_apply,bilinearComp_apply,hd,zero_apply]
  exact sub_eq_zero.mpr ((hD (inl ℝ V V) (fun v h => (hg.1 v h).2) X Y).trans
    (hD (inr ℝ V V) (fun v h => (hg.1 v h).1) X Y).symm)

theorem gap_slope (hg : RegularChange G ρ K) (hr : 0 < ρ) :
    fderiv ℝ (gap G) 0 = 0 := by
  let l := inl ℝ V V
  let r := inr ℝ V V
  have hd := ((hg.2 0 (by simpa using hr)).1.fderiv_right
    (m:=1) (by simp)).differentiableAt_one.hasFDerivAt
  have hd' (T : V →L[ℝ] V × V) : HasFDerivAt (fderiv ℝ G ∘ T)
      ((fderiv ℝ (fderiv ℝ G) 0).comp T) 0 :=
    by
      have hd₀ : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) (T 0) := by rwa [map_zero]
      exact hd₀.comp 0 T.hasFDerivAt
  let d := fun z => dir G z
  have hD : HasFDerivAt d ((ContinuousLinearMap.compL ℝ V V (V × V) r).comp (swapJet G)) 0 := by
    have he : d = fun z => l + (ContinuousLinearMap.compL ℝ V V (V × V) r) (swapJet G z) := by
      funext z
      ext X <;> simp [d,dir,l,r]
    rw [he]
    exact (((ContinuousLinearMap.compL ℝ V V (V × V) r).hasFDerivAt.comp
      0 (swapJet G).hasFDerivAt).const_add l)
  have hgap : DifferentiableAt ℝ (gap G) 0 := by
    exact ((hd' r).differentiableAt.clm_comp hD.differentiableAt).sub
      ((hd' l).differentiableAt.clm_comp (differentiableAt_const r))
  ext z X
  have hy := ((hd' r).clm_apply
    ((hasFDerivAt_const X 0).prodMk ((swapJet G).hasFDerivAt.clm_apply (hasFDerivAt_const X 0)))).sub
    ((hd' l).clm_apply (hasFDerivAt_const (r X) 0))
  have he := DFunLike.congr_fun ((hgap.hasFDerivAt.clm_apply (hasFDerivAt_const X 0)).unique hy) z
  simp only [comp_apply,add_apply,zero_apply,map_zero,zero_add,flip_apply,sub_apply,
    Function.comp_apply,ContinuousLinearMap.prod_apply,r,l,inr_apply,inl_apply] at he
  rw [he]
  rw [(axis hg hr _).2]
  simp only [swapJet,sub_apply,bilinearComp_apply,inl_apply,inr_apply,zero_apply]
  abel

end MAKH.AB.Lift
