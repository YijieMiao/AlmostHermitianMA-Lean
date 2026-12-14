module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Metric BoundedContinuousFunction

namespace MAKH.CTW

/-- Compactness of the embedding follows from equicontinuity of the
functions and an interpolation inequality between the three norms. -/
theorem compact_of_interpolation {M X Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hcont : Equicontinuous (fun x : Metric.closedBall (0:X) 1 => ⇑(ev (ι x))))
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖) :
    IsCompactOperator ι := by
  classical
  let B := Metric.closedBall (0:X) 1
  let F (x : X) := mkOfCompact (ev (ι x))
  let S := F '' B
  have hS : IsCompact (closure S) := by
    refine arzela_ascoli (Metric.closedBall (0:ℝ) ‖ev.comp ι‖) (isCompact_closedBall _ _) S ?_ ?_
    · rintro _ p ⟨x,hx,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      have hn : ‖x‖ ≤ 1 := by simpa [B,mem_closedBall] using hx
      exact ((ev (ι x)).norm_coe_le_norm p).trans (((ev.comp ι).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (mul_one _)))
    · have lift (y : S) : ∃ x : B, F x = y.val := by
        obtain ⟨x,hx,he⟩ := y.property
        exact ⟨⟨x,hx⟩,he⟩
      choose q hq using lift
      have he : ((↑) : S → M → ℝ) = (fun x : B => ⇑(ev (ι x))) ∘ q := by
        funext y p
        exact congrArg (fun f : M →ᵇ ℝ => f p) (hq y).symm
      rw [he]
      exact hcont.comp q
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall ι.toLinearMap zero_lt_one).mpr
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  apply TotallyBounded.closure
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨C,hC,hc⟩ := hint (ε / 4) (by positivity)
  have ht : TotallyBounded S := hS.totallyBounded.subset subset_closure
  obtain ⟨t,hsub,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded ht
    (ε / (2 * C)) (by positivity)
  have hx (z : t) : ∃ x ∈ B, F x = z.val := hsub z.property
  choose q hq he using hx
  let : Finite t := hfin.to_subtype
  refine ⟨Set.range (fun z : t => ι (q z)), Set.finite_range _, ?_⟩
  rintro _ ⟨x,hx',rfl⟩
  obtain ⟨a,ha,hd⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem F hx'))
  let z : t := ⟨a,ha⟩
  refine mem_iUnion₂.mpr ⟨ι (q z),⟨z,rfl⟩,?_⟩
  have h₁ : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx'
  have h₂ : ‖q z‖ ≤ 1 := by simpa [B,mem_closedBall] using hq z
  have h₃ : ‖x - q z‖ ≤ 2 := by linarith [norm_sub_le x (q z)]
  have h₄ : dist (F x) (F (q z)) < ε / (2 * C) := by rw [he]; exact hd
  have h₅ : ‖ev (ι (x - q z))‖ < ε / (2 * C) := by
    rw [map_sub,map_sub,← dist_eq_norm]
    exact h₄
  rw [mem_ball]
  change dist (ι x) (ι (q z)) < ε
  rw [dist_eq_norm,← map_sub]
  refine (hc _).trans_lt ?_
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ε / 4 by positivity),
    (lt_div_iff₀ (by positivity : (0:ℝ) < 2*C)).mp h₅]

end MAKH.CTW
