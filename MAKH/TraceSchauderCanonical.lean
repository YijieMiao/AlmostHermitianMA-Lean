module

public import MAKH.TraceSchauderBall
public import MAKH.TraceWindowDistance

@[expose] public section

noncomputable section
open Set Metric Topology Filter TopologicalSpace Bundle Module
open MAKH.Chart MAKH.AH MAKH.CTW
open scoped Manifold ContDiff NNReal
namespace MAKH.TraceSchauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- A local estimate in a fixed manifold chart, valid around *every*
point in its target. Both the neighbourhood and the constant are fixed
before the solution, the source and its Hölder constant. -/
theorem canonical (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) :
    ∃ U ∈ 𝓝 x, ∃ K : ℝ, 0 < K ∧ ∀ (f y : C(M,ℝ)) (C : ℝ≥0),
    ContMDiff I₀ 𝓘(ℝ) ∞ f → HolderWith C α y → Canonical n hw f y →
    (∀ z ∈ U, JetBound (K*(‖y‖+(C:ℝ)+‖f‖)) (localPotential E f p) z) ∧
    HolderOnWith (K*(‖y‖+(C:ℝ)+‖f‖)).toNNReal α (Jet.d2 (localPotential E f p)) U := by
  obtain ⟨m,⟨T⟩⟩ : ∃ m : ℕ, Nonempty (E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m+1))) := by
    refine ⟨finrank ℝ E-1,?_⟩
    rw [show finrank ℝ E - 1 + 1 = finrank ℝ E by omega]
    exact ⟨(stdOrthonormalBasis ℝ E).repr⟩
  have hx' : x ∈ (extChartAt I₀ p).target := by simpa [mfld_simps] using hx
  obtain ⟨L,hL,V,hV,hLip⟩ := Frozen.local_chart_distance p x hx'
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((chartAt E p).open_target.mem_nhds hx) hV)
  let R := min r 1
  have hR : 0 < R := lt_min hr zero_lt_one
  have hsub' := (closedBall_subset_closedBall (min_le_left r 1)).trans hsub
  obtain ⟨K,hK,he⟩ := canonical_ball hd hJ hw T hα hα' p x hR (min_le_right _ _)
    (fun _ hz ↦ (hsub' hz).1)
  let D := 1+L^(α:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hD' : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨closedBall x (R/2), closedBall_mem_nhds x (half_pos hR),K*D,mul_pos hK hD,?_⟩
  intro f y C hf hy heq
  let N := ‖y‖+(C:ℝ)+‖f‖
  have hN : 0 ≤ N := by unfold N; positivity
  let A : ℝ≥0 := ⟨D*N,mul_nonneg hD.le hN⟩
  have hm (z : M) : |f z| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm z).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ ‖y‖+(C:ℝ))).trans
        (le_mul_of_one_le_left hN hD'))
  have hh : HolderOnWith A α (localPotential E y p) (closedBall x R) := by
    refine HolderOnWith.of_dist_le ?_
    intro z hz w hw'
    have h := hLip z (hsub' hz).2 w (hsub' hw').2
    refine (hy.dist_le _ _).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg h α.coe_nonneg) C.coe_nonneg).trans ?_)
    rw [Real.mul_rpow hL.le dist_nonneg,← mul_assoc,mul_comm (C:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (show (C:ℝ) ≤ N by unfold N; linarith only [norm_nonneg y,norm_nonneg f])
      C.coe_nonneg hD.le) (by positivity)
  have h := he f y A hf hm hh heq
  rw [show K*(A:ℝ) = K*D*(‖y‖+(C:ℝ)+‖f‖) from (mul_assoc K D N).symm] at h
  exact h

end MAKH.TraceSchauder

