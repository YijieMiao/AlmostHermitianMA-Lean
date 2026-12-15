module
public import DiniEndpoint.ABLiftInterface
public import DiniEndpoint.ABDetChain

/-! Commuting the first fibre Taylor polynomial with the lifted trace. -/
@[expose] public section
noncomputable section
open Filter Topology Metric Set ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB.Lift
open OrbitCenter Profile
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

  {f : ℝ × V → ℝ}

def along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : W) (g : W → ℝ) (p : W) := fderiv ℝ g p v

section Commute
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : W → ℝ} {x : W}

theorem along_smooth (h : ContDiffAt ℝ ∞ g x) (v : W) :
    ContDiffAt ℝ ∞ (along v g) x :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem along_twice (h : ContDiffAt ℝ ∞ g x) (v w : W) :
    along w (along v g) x = Jet.d2 g x w v := by
  have hd := ((h.fderiv_right (m:=1) (by simp)).differentiableAt_one.hasFDerivAt).clm_apply
    (hasFDerivAt_const v x)
  unfold along
  rw [hd.fderiv]
  simp [Jet.d2]

theorem commute (h : ContDiffAt ℝ ∞ g x) (v w : W) :
    along w (along v g) x = along v (along w g) x := by
  rw [along_twice h,along_twice h]
  exact h.isSymmSndFDerivAt (by simp) w v

theorem commute_twice (h : ContDiffAt ℝ ∞ g x) (v w : W) :
    along w (along v (along v g)) x = along v (along v (along w g)) x := by
  rw [commute (along_smooth h v)]
  have he : along w (along v g) =ᶠ[𝓝 x] along v (along w g) := by
    filter_upwards [(h.of_le (m:=2) (by simp)).eventually (by simp)] with y hy
    have hi (X Y : W) : along X (along Y g) y = Jet.d2 g y X Y := by
      have hd := ((hy.fderiv_right (m:=1) le_rfl).differentiableAt_one.hasFDerivAt).clm_apply
        (hasFDerivAt_const Y y)
      unfold along
      rw [hd.fderiv]
      simp [Jet.d2]
    rw [hi,hi]
    exact hy.isSymmSndFDerivAt (by simp) w v
  exact DFunLike.congr_fun he.fderiv_eq v

end Commute

theorem slice (h : ContDiffAt ℝ ∞ f (0,0)) (X : V) :
    (∀ᶠ t : ℝ in 𝓝 0, fderiv ℝ (fun a => f (t,a)) 0 X = along (0,X) f (t,0)) ∧
    (∀ᶠ t : ℝ in 𝓝 0, Jet.d2 (fun a => f (t,a)) 0 X X =
      along (0,X) (along (0,X) f) (t,0)) := by
  have he : ∀ᶠ p : ℝ × V in 𝓝 (0,0),
      fderiv ℝ (fun a => f (p.1,a)) p.2 X = along (0,X) f p := by
    filter_upwards [(h.of_le (m:=1) (by simp)).eventually (by simp)] with p hp
    have hh : HasFDerivAt (fun a => (p.1,a)) (inr ℝ ℝ V) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
    exact DFunLike.congr_fun ((hp.differentiableAt_one.hasFDerivAt.comp p.2 hh).fderiv) X
  have hh : Tendsto (fun t : ℝ => (t,(0:V))) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  refine ⟨hh.eventually he,?_⟩
  filter_upwards [hh.eventually (eventually_eventually_nhds.mpr he),
    hh.eventually ((h.of_le (m:=2) (by simp)).eventually (by simp))] with t ht hv
  have hd : HasFDerivAt (fun a => (t,a)) (inr ℝ ℝ V) 0 :=
    (hasFDerivAt_const t (0:V)).prodMk (hasFDerivAt_id _)
  have hu : ContDiffAt ℝ 2 (fun a => f (t,a)) (0:V) :=
    hv.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hd₁ := ((hu.fderiv_right (m:=1) le_rfl).differentiableAt_one.hasFDerivAt).clm_apply
    (hasFDerivAt_const X 0)
  have hd₂ : DifferentiableAt ℝ (along (0,X) f) (t,0) :=
    (hv.fderiv_right (m:=1) le_rfl).differentiableAt_one.clm_apply (differentiableAt_const _)
  have ht' : along X (fun a => f (t,a)) =ᶠ[𝓝 0] (fun a => along (0,X) f (t,a)) := by
    exact hd.continuousAt.tendsto.eventually ht
  have hy := DFunLike.congr_fun (hd₁.unique
    ((hd₂.hasFDerivAt.comp 0 hd).congr_of_eventuallyEq ht')) X
  simpa [Jet.d2,along] using hy

theorem in_time (h : ContDiffAt ℝ ∞ f (0,0)) :
    HasDerivAt (fun t => f (t,0)) (along (1,(0:V)) f (0,0)) 0 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem partials (h : ContDiffAt ℝ ∞ f (0,0)) (X : V) :
    let g := fun a => along (1,(0:V)) f (0,a)
    HasDerivAt (fun t => fderiv ℝ (fun a => f (t,a)) 0 X) (fderiv ℝ g 0 X) 0 ∧
    HasDerivAt (fun t => Jet.d2 (fun a => f (t,a)) 0 X X) (Jet.d2 g 0 X X) 0 := by
  intro g
  obtain ⟨h₁,h₂⟩ := slice h X
  obtain ⟨h₃,h₄⟩ := slice (along_smooth h (1,0)) X
  have hd₁ := in_time (along_smooth h (0,X))
  have hd₂ := in_time (along_smooth (along_smooth h (0,X)) (0,X))
  rw [commute h,← h₃.self_of_nhds] at hd₁
  rw [commute_twice h,← h₄.self_of_nhds] at hd₂
  exact ⟨hd₁.congr_of_eventuallyEq h₁,hd₂.congr_of_eventuallyEq h₂⟩

end MAKH.AB.Lift
