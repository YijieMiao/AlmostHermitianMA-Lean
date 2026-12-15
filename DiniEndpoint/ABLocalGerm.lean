module

public import DiniEndpoint.ABLocalCenter

/-! Exact local germs on closed balls, including their boundaries. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] {o : M} {R : ℝ}
  {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

theorem raw_extended (hR : 0 < R) (u : M → ℝ) (Q : ℕ → E → ℝ) (i : ℕ)
    {x : E} (hx : x ∈ (chartAt E o).target) (hx' : x ∈ ball (chartAt E o o) (2 * radius R i)) :
    localPotential E (raw u o R Q i) o x =
      localPotential E u o x + (Q i (x - chartAt E o o) - Q 0 (x - chartAt E o o)) := by
  rw [mem_ball,dist_eq_norm] at hx'
  unfold localPotential
  simp only [Function.comp_apply,raw]
  congr 1
  rw [← Finset.sum_range_sub (fun k => Q k (x - chartAt E o o)) i]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [correction,ite_eq_left ((chartAt E o).map_target hx),(chartAt E o).right_inv hx]
  apply bumpTerm_inner hR
  have he : radius R (k+1) = radius R k * (1/4) := by simp [radius,pow_succ,mul_assoc]
  have hle := radius_antitone hR (show k+1 ≤ i from Finset.mem_range.mp hk)
  linarith only [he,hle,hx']

theorem normalized_rescaled_germ (hR : 0<R) (hf : Fits E o R) (u : M → ℝ)
    (d : Plane j A) (L T : ℕ → ℝ) (i : ℕ) {z : E}
    (hz : z ∈ closedBall (chartAt E o o) (radius R i)) :
    ∃ c c' : ℝ, let U := normalized u o R (d.model L T)
                 let ρ := radius R i
                 let y := fun x => ρ⁻¹ • (x - chartAt E o o)
                 let a := fun X => d.γ * d.proj X
                 let b := fun X => A X (j X)/2 - d.γ*d.proj X
                 (localPotential E (U i) o =ᶠ[𝓝 z] fun x => localPotential E u o x +
                   ρ^2 * ((L i - L 0)*a (y x) + (T i - T 0)*b (y x)) + c) ∧
                 (localPotential E (U (i+1)) o =ᶠ[𝓝 z] fun x => localPotential E (U i) o x +
                   ρ^2 * ((L (i+1)-L i)*((unitBump E) (y x)*a (y x)) +
                     (T (i+1)-T i)*((unitBump E) (y x)*b (y x))) + c') := by
  let S := fun k => sSup (range (raw u o R (d.model L T) k))
  refine ⟨-S i,S i - S (i+1),?_⟩
  intro U ρ y a b
  have hr : 0 < ρ := radius_pos hR i
  have hh (k : ℕ) (x : E) : d.model L T k (x - chartAt E o o) =
      ρ^2 * (L k * a (y x) + T k * b (y x)) := by
    have he : d.model L T k (x - chartAt E o o) = ρ^2 * d.model L T k (y x) := by
      unfold y
      rw [d.homogeneous]
      field_simp
    rw [he,Plane.model]
    unfold a b
    ring
  have hT := (chartAt E o).open_target.mem_nhds
    (hf (closedBall_subset_closedBall (radius_mem hR i).2 hz))
  have hB := isOpen_ball.mem_nhds (show z ∈ ball (chartAt E o o) (2*ρ) from
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by change ρ < 2*ρ; linarith only [hr])))
  constructor
  · filter_upwards [hT,hB] with x hx hx'
    change localPotential E (raw u o R (d.model L T) i) o x - S i = _
    rw [raw_extended hR u _ i hx hx',hh,hh]
    ring
  · filter_upwards [hT] with x hx
    have he : localPotential E (raw u o R (d.model L T) (i+1)) o x =
        localPotential E (raw u o R (d.model L T) i) o x +
          unitBump E (y x) * (d.model L T (i+1) (x-chartAt E o o) -
            d.model L T i (x-chartAt E o o)) := by
      simp only [localPotential,Function.comp_apply,raw,Finset.sum_range_succ,add_assoc]
      rw [correction,ite_eq_left ((chartAt E o).map_target hx),(chartAt E o).right_inv hx]
      rfl
    change localPotential E (raw u o R (d.model L T) (i+1)) o x - S (i+1) =
      (localPotential E (raw u o R (d.model L T) i) o x - S i) + _ + _
    rw [he,hh,hh]
    ring

end MAKH.ABSharp
