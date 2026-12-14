module

public import MAKH.CTWRealIteration

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local solvability on a linear class of right hand sides. Neither
density of the class nor surjectivity of the derivative on the whole
Banach space is needed. The correction is taken at the initial derivative. -/
theorem open_on_class (P : X → Prop) (Q : Y → Prop)
    (hp : P 0) (hadd : ∀ x z, P x → P z → P (x + z))
    (hsub : ∀ y w, Q y → Q w → Q (y - w))
    (A : X → Y) (N : X →L[ℝ] Y) (h0 : A 0 = 0)
    (hd : HasStrictFDerivAt A N 0)
    (ha : ∀ᶠ x in 𝓝 (0:X), P x → Q (A x))
    (hi : ∃ K : ℝ, 0 < K ∧ ∀ y, Q y → ∃ x, P x ∧ N x = y ∧ ‖x‖ ≤ K*‖y‖)
    {U : Set X} (hu : U ∈ 𝓝 (0:X)) :
    ∀ᶠ y in 𝓝 (0:Y), Q y → ∃ x ∈ U, A x = y := by
  obtain ⟨K,hK,hi⟩ := hi
  let c : NNReal := ⟨(2*K)⁻¹,by positivity⟩
  have hc : 0 < c := NNReal.coe_pos.mp (by change 0 < (2*K)⁻¹; positivity)
  obtain ⟨s,hs,hf⟩ := hd.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hu (inter_mem hs ha))
  have hm (x : X) (hx : ‖x‖ ≤ r) : x ∈ U ∧ x ∈ s ∧ (P x → Q (A x)) :=
    hr' (by simpa only [mem_closedBall,dist_zero_right] using hx)
  filter_upwards [closedBall_mem_nhds (0:Y) (show 0 < r/(2*K) by positivity)] with y hy
  intro hq
  have hsmall : 2*K*‖y‖ ≤ r := by
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ (by positivity),mul_comm] at hy
    exact hy
  suffices ∃ x ∈ closedBall (0 : X) r, A x = y by
    obtain ⟨x,hx,he⟩ := this
    exact ⟨x,(hr' hx).1,he⟩
  refine iterate_residual P hp A h0 y hK hsmall
    (hf.continuousOn.mono (fun _ hx ↦ (hr' hx).2.1)) ?_
  intro x hx hxr
  have hx' := hm x ((le_add_of_nonneg_right (by positivity)).trans hxr)
  obtain ⟨d,hd',hN,hn⟩ := hi _ (hsub _ _ hq (hx'.2.2 hx))
  rw [norm_sub_rev] at hn
  have hx'' := hm (x + d) (by
    linarith only [hxr,hn,norm_add_le x d,show 0 ≤ K*‖A x - y‖ by positivity])
  refine ⟨x+d,hadd _ _ hx hd',by rwa [add_sub_cancel_left],?_⟩
  have h := hf _ hx''.2.1 _ hx'.2.1
  rw [add_sub_cancel_left,hN,sub_sub_sub_cancel_right] at h
  refine h.trans ?_
  change (2*K)⁻¹ * ‖d‖ ≤ _
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [hn]

end MAKH.CTW
