module

public import DiniEndpoint.ABRescaleJet

/-! The frozen response of a quadratic and the exact inner and outer germs. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Frozen

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem quadratic_jets {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hq : ∀ (s : ℝ) (x : E), f (s • x) = f x * s^2) (y : E) :
    fderiv ℝ f 0 = 0 ∧ fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ f) 0 := by
  have he (s : ℝ) (hs : 0 < s) : scaledProfile 0 s f = f := by
    funext x
    rw [scaledProfile,sub_zero,hq]
    field_simp
  constructor
  · have h := (scaled_jets (by norm_num : (0:ℝ) < 2) 0 f 0).1
    rw [he _ (by norm_num),sub_zero,smul_zero,two_smul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  · have hc : Continuous (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (s • y)) := by
      have h₁ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m:=∞) (by simp)
      exact (h₁.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
    have ht : Tendsto (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (s • y)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ f) 0)) := by
      simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := (scaled_jets (show 0<s from hs) 0 f (s • y)).2
    rw [he _ hs,sub_zero,inv_smul_smul₀ (show 0<s from hs).ne'] at h
    exact h.symm

theorem response_frozen (o : E) (J : E → E →L[ℝ] E) (v : Fin n → E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hq : ∀ (s : ℝ) (x : E), f (s • x) = f x * s^2)
    (s : ℝ) (y : E) : response J o v f (0,y) = response J o v f (s,0) := by
  obtain ⟨h1,h2⟩ := quadratic_jets hf hq y
  ext i k
  simp [response,profileValue,h1,h2]

variable [FiniteDimensional ℝ E]

theorem response_cut_zero (o : E) (J : E → E →L[ℝ] E) (v : Fin n → E)
    (f : E → ℝ) (s : ℝ) {y : E} (hy : 3/4 < ‖y‖) :
    response J o v (fun x => unitBump E x * f x) (s,y) = 0 := by
  have he : (fun x => unitBump E x * f x) =ᶠ[𝓝 y] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with x hx
    have h : unitBump E x = 0 := (unitBump E).zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hx)
    exact (congrArg (· * f x) h).trans (zero_mul _)
  have h1 := he.fderiv_eq (𝕜:=ℝ)
  have h2 := (he.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
  have hz : fderiv ℝ (fun _ : E => (0:ℝ)) = 0 := by funext x; simp
  rw [hz] at h1 h2
  ext i k
  simp [response,profileValue,h1,h2]
  rfl

theorem response_cut_inner (o : E) (J : E → E →L[ℝ] E) (v : Fin n → E)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) {y : E} (hy : ‖y‖ ≤ 1/2) :
    response J o v (fun x => unitBump E x * f x) (s,y) = response J o v f (s,y) := by
  let g := fun x => unitBump E x * f x
  have hg : ContDiff ℝ ∞ g := (unitBump E).contDiff.mul hf
  have hc (u : E → ℝ) (hu : ContDiff ℝ ∞ u) : Continuous (fderiv ℝ (fderiv ℝ u)) := by
    have h' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m:=∞) (by simp)
    exact h'.continuous_fderiv (by simp)
  have hclosed : IsClosed {x | fderiv ℝ g x = fderiv ℝ f x ∧
      fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x} :=
    (isClosed_eq (hg.continuous_fderiv (by simp)) (hf.continuous_fderiv (by simp))).inter
      (isClosed_eq (hc _ hg) (hc _ hf))
  have hsub : ball (0:E) (1/2) ⊆ {x | fderiv ℝ g x = fderiv ℝ f x ∧
      fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x} := by
    intro x hx
    have he : g =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      unfold g
      rw [(unitBump E).one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
    exact ⟨he.fderiv_eq,(he.fderiv (𝕜:=ℝ)).fderiv_eq⟩
  have hmem : y ∈ closure (ball (0:E) (1/2)) := by
    rwa [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0),mem_closedBall,dist_zero_right]
  obtain ⟨h1,h2⟩ := closure_minimal hsub hclosed hmem
  change response J o v g (s,y) = _
  ext i k
  simp only [response,profileValue,Matrix.of_apply,h1,h2]

end MAKH.ABSharp
