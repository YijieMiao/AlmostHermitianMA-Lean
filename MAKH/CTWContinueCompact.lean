module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import MAKH.CTWSolveCompact
public import MAKH.CTWPathAtlas

@[expose] public section

noncomputable section

open Bundle Set Filter Metric Topology
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- Pointwise differentiability of every function in the Banach space
bounds all its difference quotients at one centre. Uniform boundedness
then makes the estimate uniform on the unit ball. -/
theorem unit_equicontinuous [ChartedSpace E M] (T : X →L[ℝ] C(M, ℝ))
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 1 (T x)) :
    Equicontinuous (fun x : closedBall (0 : X) 1 ↦ ⇑(T x)) := by
  intro p
  let a := extChartAt 𝓘(ℝ,E) p
  let b := a p
  let P (y : E) := (ContinuousMap.evalCLM ℝ (a.symm y)).comp T
  let D (y : E) := (dist y b)⁻¹ • (P y - P b)
  have hbound (x : X) : ∃ C, ∀ y : E, ‖D y x‖ ≤ C := by
    let u := (T x) ∘ a.symm
    have hd : ContDiffAt ℝ 1 u b := by
      simpa [u, a, b, mfld_simps] using ((contMDiffAt_iff.mp (hu x p)).2.contDiffAt (by simp [mfld_simps]))
    obtain ⟨c, hc⟩ := (hd.differentiableAt one_ne_zero).isBigO_sub.bound
    obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp hc
    refine ⟨max c (δ⁻¹ * (‖T x‖ + ‖T x‖)), fun y ↦ ?_⟩
    change ‖(dist y b)⁻¹ • (u y - u b)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (dist y b)⁻¹)]
    by_cases he : y = b
    · subst y
      exact le_max_of_le_right (by rw [sub_self,norm_zero,mul_zero]; positivity)
    have hy := dist_pos.mpr he
    by_cases h : dist y b < δ
    · apply le_max_of_le_left
      rw [inv_mul_le_iff₀ hy, mul_comm, dist_eq_norm]
      exact hf h
    apply le_max_of_le_right
    refine mul_le_mul (by simpa [one_div] using one_div_le_one_div_of_le hδ (not_lt.mp h))
      ((norm_sub_le _ _).trans (add_le_add ((T x).norm_coe_le_norm _)
        ((T x).norm_coe_le_norm _))) (norm_nonneg _) (by positivity)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := D) hbound
  let K := max C 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_
  have ht : Tendsto a (𝓝 p) (𝓝 b) := continuousAt_extChartAt p
  filter_upwards [ht (ball_mem_nhds b (div_pos hε hK)),
    extChartAt_source_mem_nhds (I := 𝓘(ℝ,E)) p] with q hq hs
  intro x
  by_cases h : a q = b
  · have hqp : q = p := a.injOn (by exact hs) (mem_extChartAt_source p) h
    simpa [hqp] using hε
  have hb : ‖D (a q) x‖ ≤ K := by
    have hx : ‖(x : X)‖ ≤ 1 := by simpa only [dist_zero_right] using (mem_closedBall.mp x.property)
    exact ((D _).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ((hC _).trans (le_max_left _ _)))
  change ‖(dist (a q) b)⁻¹ • ((T x) (a.symm (a q)) - (T x) (a.symm (a p)))‖ ≤ K at hb
  rw [a.left_inv hs,a.left_inv (mem_extChartAt_source p),norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (dist (a q) b)⁻¹),
    inv_mul_le_iff₀ (dist_pos.mpr h)] at hb
  rw [dist_comm,dist_eq_norm]
  exact hb.trans_lt ((lt_div_iff₀ hK).mp hq)

end MAKH.CTW
