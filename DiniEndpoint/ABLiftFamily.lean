module
public import DiniEndpoint.ABLiftSmooth

/-! Uniform Taylor constants on a neighborhood of the diagonal. -/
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

open Bundle Manifold TauCeti.Manifold
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [FiniteDimensional ℝ V]
  {g : M → V × V → V} {a : M → V → V →L[ℝ] V →L[ℝ] V} {x : M}
local notation "I₁" => I.prod 𝓘(ℝ,V)
local notation "I₂" => I.prod 𝓘(ℝ,V × V)

omit [FiniteDimensional ℝ V] in
theorem Controlled.mono (h : Controlled G b ρ K) {r C : ℝ} (hr : r ≤ ρ) (hc : K ≤ C) :
    Controlled G b r C := by
  refine ⟨⟨fun z hz => h.regular.1 z (hz.trans_le hr),?_⟩,h.first.mono hr hc,
    h.second.mono hr hc,h.velocity.mono hr hc,h.acceleration.mono hr hc,
    h.drift.mono hr hc,h.raw.mono hr hc⟩
  intro z hz
  obtain ⟨hs,h₁,h₂⟩ := h.regular.2 z (hz.trans_le hr)
  exact ⟨hs,h₁.trans hc,h₂.trans (by gcongr)⟩

theorem local_family (hg : ∀ᶠ p : M × (V × V) in 𝓝 (x,0),
    ContMDiffAt I₂ 𝓘(ℝ,V) ∞ (Function.uncurry g) p)
    (ha : ∀ᶠ p : M × V in 𝓝 (x,0), ContMDiffAt I₁ 𝓘(ℝ,B) ∞ (Function.uncurry a) p)
    (hr : 0 < ρ) (he : ∀ y ∈ ball x ρ, ∀ v : V, ‖v‖ < ρ →
      g y (0,v) = v ∧ g y (v,0) = v) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ r ≤ ρ ∧ ∀ y ∈ ball x r, Controlled (g y) (a y) r C := by
  have hj := family hg ha
  obtain ⟨r0,C0,hr0,hC0,hf0⟩ := local_control (I:=I) (x:=x) (g:=fun y => left (g y))
    (hj.mono (fun _ h => h.1))
  obtain ⟨r1,C1,hr1,hC1,hf1⟩ := local_control (I:=I) (x:=x) (g:=fun y => right (g y))
    (hj.mono (fun _ h => h.2.1))
  obtain ⟨r2,C2,hr2,hC2,hf2⟩ := local_control (I:=I) (x:=x) (g:=fun y => gap (g y))
    (hj.mono (fun _ h => h.2.2.1))
  obtain ⟨r3,C3,hr3,hC3,hf3⟩ := local_control (I:=I) (x:=x) (g:=fun y => accel (g y))
    (hj.mono (fun _ h => h.2.2.2.1))
  obtain ⟨r4,C4,hr4,hC4,hf4⟩ := local_control (I:=I) (x:=x) (g:=fun y => drift (g y) (a y))
    (hj.mono (fun _ h => h.2.2.2.2))
  obtain ⟨r5,C5,hr5,hC5,hf5⟩ := local_control (I:=I) (x:=x) (g:=fun y => a y)
    ha
  obtain ⟨r6,C6,hr6,hC6,hf6⟩ := local_control (I:=I) (x:=x)
    (g:=fun y => fderiv ℝ (fderiv ℝ (g y)))
    (hg.mono fun _ h => smooth_fiber_derivative (smooth_fiber_derivative h))
  obtain ⟨r7,hr7,hf7⟩ := (Metric.mem_nhds_iff.mp hg)
  let r := min r0 (min r1 (min r2 (min r3 (min r4 (min r5 (min r6 (min r7 ρ)))))))
  let C := max C0 (max C1 (max C2 (max C3 (max C4 (max C5 (max C6 1))))))
  have h₁ : 0 < r := by unfold r; positivity
  have h₂ : 1 ≤ C := by unfold C; simp [le_max_iff]
  have h₃ : r ≤ ρ := by unfold r; simp [min_le_iff]
  refine ⟨r,C,h₁,h₂,h₃,?_⟩
  intro y hy
  have hr' : ∀ d : ℝ, r ≤ d → y ∈ ball x d := fun _ h => ball_subset_ball h hy
  refine ⟨⟨fun z hz => he y (hr' _ h₃) z (hz.trans_le h₃),?_⟩,
    (hf0 y (hr' _ (by unfold r; simp))).mono (by unfold r; simp) (by unfold C; simp),
    (hf1 y (hr' _ (by unfold r; simp [min_le_iff]))).mono (by unfold r; simp [min_le_iff]) (by unfold C; simp [le_max_iff]),
    (hf2 y (hr' _ (by unfold r; simp [min_le_iff]))).mono (by unfold r; simp [min_le_iff]) (by unfold C; simp [le_max_iff]),
    (hf3 y (hr' _ (by unfold r; simp [min_le_iff]))).mono (by unfold r; simp [min_le_iff]) (by unfold C; simp [le_max_iff]),
    (hf4 y (hr' _ (by unfold r; simp [min_le_iff]))).mono (by unfold r; simp [min_le_iff]) (by unfold C; simp [le_max_iff]),
    (hf5 y (hr' _ (by unfold r; simp [min_le_iff]))).mono (by unfold r; simp [min_le_iff]) (by unfold C; simp [le_max_iff])⟩
  intro z hz
  have hh : (y,z) ∈ ball (x,0) r7 := by
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    exact (max_lt (mem_ball.mp hy) hz).trans_le (by unfold r; simp [min_le_iff])
  have hl : ContMDiffAt 𝓘(ℝ,V × V) I₂ ∞ (fun t => (y,t)) z :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hj' := (hf6 y (hr' _ (by unfold r; simp [min_le_iff]))).mono
    (r:=r) (C:=C) (by unfold r; simp [min_le_iff]) (by unfold C; simp [le_max_iff])
  exact ⟨((@hf7 _ hh).comp z hl).contDiffAt, hj'.bound z hz,hj'.lip z hz⟩

end MAKH.AB.Lift
