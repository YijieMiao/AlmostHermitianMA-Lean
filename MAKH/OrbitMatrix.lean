module

public import MAKH.PairedMatrix

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open scoped Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MAKH.Paired
open Profile

/-- The compact parameter interval with the original probability law. -/
def closedLaw : Measure (Icc (-1:ℝ) 1) :=
  intervalLaw.map (Set.projIcc (-1:ℝ) 1 (by norm_num))

instance closedLaw_probability : IsProbabilityMeasure closedLaw :=
  (Measure.isProbabilityMeasure_map_iff continuous_projIcc.measurable.aemeasurable).mpr inferInstance

theorem closedLaw_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f segment) :
    (∫ z, f z.val ∂closedLaw) = ∫ z, f z ∂intervalLaw := by
  have hc : Continuous (fun z : Icc (-1:ℝ) 1 => f z.val) := continuousOn_iff_continuous_domRestrict.mp hf
  unfold closedLaw
  rw [integral_map continuous_projIcc.measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_segment] with z hz
  rw [Set.projIcc_of_mem _ hz]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matVal_mean {A : ℝ → Matrix ι ι ℂ} (hA : ContinuousOn A segment) (v : ι → ℂ) :
    matVal (∫ z, A z ∂intervalLaw) v = ∫ z, matVal (A z) v ∂intervalLaw := by
  let q : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by rw [add_mulVec,dotProduct_add]
      map_smul' := fun c M ↦ by rw [smul_mulVec,dotProduct_smul]; rfl }
  let Q := Complex.reCLM.comp (LinearMap.toContinuousLinearMap q)
  exact (Q.integral_comp_comm (law_int hA)).symm

set_option maxHeartbeats 1400000 in
theorem interval_deficit {A : Matrix ι ι ℂ} {Y V : ℝ → Matrix ι ι ℂ} {s R ω : ℝ}
    (hA : A.PosDef) (hs : 0 < s)
    (hY : ∀ z ∈ segment, (Y z).PosDef)
    (cY : ContinuousOn Y segment) (cV : ContinuousOn V segment)
    (hmean : (∫ z, V z ∂intervalLaw) = 0)
    (hV : ∀ z ∈ segment, ‖V z‖ ≤ R) (hR : R ≤ 1/2)
    (hmod : ∀ z ∈ segment, Real.log A.det.re - Real.log (Y z).det.re ≤ ω) :
    let P := fun z => star (1+V z) * Y z * (1+V z)
    let N := ∫ z, P z ∂intervalLaw
    N.PosDef ∧ Real.log (s • A).det.re - Real.log N.det.re ≤
      Fintype.card ι * (s-1) + ω + 8*Fintype.card ι*R^2 := by
  intro P N
  have cY' := continuousOn_iff_continuous_domRestrict.mp cY
  have cV' := continuousOn_iff_continuous_domRestrict.mp cV
  have cT : ContinuousOn (fun z => 1+V z) segment := continuousOn_const.add cV
  have cP : ContinuousOn P segment := (cT.star.mul cY).mul cT
  have hx := matrix_pullback_det_deficit (μ:=closedLaw) (U:=fun _ => 1)
    (A:=fun z => Y z.val) (V:=fun z => V z.val) hA hs (fun z => hY _ z.property)
    (fun _ => by simp) cY' continuous_const cV' ((closedLaw_int cV).trans hmean)
    (fun z => hV _ z.property) hR (fun z => hmod _ z.property)
  simp only [one_mul] at hx
  unfold N
  rw [← closedLaw_int cP]
  refine ⟨hx.1,?_⟩
  have he := hx.2
  rw [Real.log_div (Complex.pos_iff.mp (hA.smul hs).det_pos).1.ne'
    (Complex.pos_iff.mp hx.1.det_pos).1.ne'] at he
  exact he

end MAKH.Paired
