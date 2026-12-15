module
public import DiniEndpoint.ABLiftJet

/-! First-order remainders with uniform control in a base parameter. -/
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

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W}

structure Control (f : V → W) (ρ K : ℝ) : Prop where
  bound : ∀ z, ‖z‖ < ρ → ‖f z‖ ≤ K
  lip : ∀ z, ‖z‖ < ρ → ‖f z - f 0‖ ≤ K * ‖z‖
  taylor : ∀ z, ‖z‖ < ρ → ‖f z - f 0 - fderiv ℝ f 0 z‖ ≤ K * ‖z‖^2
  smooth : ∀ z, ‖z‖ < ρ → ContDiffAt ℝ ∞ f z

theorem Control.mono (h : Control f ρ K) {r C : ℝ} (hr : r ≤ ρ) (hc : K ≤ C) :
    Control f r C :=
  ⟨fun z hz => (h.bound z (hz.trans_le hr)).trans hc,
    fun z hz => (h.lip z (hz.trans_le hr)).trans (by gcongr),
    fun z hz => (h.taylor z (hz.trans_le hr)).trans (by gcongr),
    fun z hz => h.smooth z (hz.trans_le hr)⟩

theorem taylor (_hr : 0 < ρ) (hK : 0 < K)
    (hd : ∀ z, ‖z‖ < ρ → DifferentiableAt ℝ f z)
    (hc : ∀ z, ‖z‖ < ρ → ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ K * ‖z‖)
    (z : V) (hz : ‖z‖ < ρ) :
    ‖f z - f 0 - fderiv ℝ f 0 z‖ ≤ K * ‖z‖^2 := by
  let L := fderiv ℝ f 0
  have hf (y) (hy : y ∈ closedBall (0:V) ‖z‖) :
      HasFDerivWithinAt (fun t => f t - f 0 - L t) (fderiv ℝ f y - L)
        (closedBall (0:V) ‖z‖) y :=
    (((hd y ((mem_closedBall_zero_iff.mp hy).trans_lt hz)).hasFDerivAt.sub_const
      (f 0)).sub L.hasFDerivAt).hasFDerivWithinAt
  have hh (y) (hy : y ∈ closedBall (0:V) ‖z‖) : ‖fderiv ℝ f y - L‖ ≤ K * ‖z‖ :=
    (hc y ((mem_closedBall_zero_iff.mp hy).trans_lt hz)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hK.le)
  have he := (convex_closedBall (0:V) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hf hh (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [L,sq,mul_assoc] using he

open Bundle Manifold TauCeti.Manifold
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

theorem local_control {g : M → V → W} {x : M}
    (hs : ∀ᶠ p : M × V in 𝓝 (x,0),
      ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,W) ∞ (Function.uncurry g) p) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ y ∈ ball x δ, Control (g y) δ K := by
  obtain ⟨r,C,hr,hC,h⟩ := local_bound hs
  obtain ⟨s,D,h₁,h₂,h'⟩ := local_bound (I:=I) (x:=x) (f:=fun y => fderiv ℝ (g y))
    (hs.mono (fun _ hp => smooth_fiber_derivative hp))
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp hs
  let δ := min d (min r s)
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hb : δ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,max C D,hδ,hC.trans_le (le_max_left _ _),?_⟩
  intro y hy
  have hj (v : V) (hv : ‖v‖ < δ) : ContDiffAt ℝ ∞ (g y) v := by
    have hm : (y,v) ∈ ball (x,0) d := by
      rw [mem_ball,Prod.dist_eq,dist_zero_right]
      exact (max_lt (mem_ball.mp hy) hv).trans_le (min_le_left _ _)
    have hl : ContMDiffAt 𝓘(ℝ,V) (I.prod 𝓘(ℝ,V)) ∞ (fun t => (y,t)) v :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (((@hh _ hm).comp v hl).contDiffAt)
  refine ⟨fun z hz => (h y (ball_subset_ball ha hy) z (hz.trans_le ha)).1.trans (le_max_left _ _),
    fun z hz => (h y (ball_subset_ball ha hy) z (hz.trans_le ha)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_,hj⟩
  exact taylor hδ (hC.trans_le (le_max_left _ _))
    (fun z hz => (hj z hz).differentiableAt (by simp))
    (fun z hz => (h' y (ball_subset_ball hb hy) z (hz.trans_le hb)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end MAKH.AB.Lift
