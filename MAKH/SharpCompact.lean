module

public import MAKH.SharpSlope

@[expose] public section
open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] [DecidableEq ι]
  {κ : ℝ}

/-- Uniform boundedness and a common modulus for the supporting planes. Both
constants are chosen before the solution, the right hand side or the centre. -/
theorem compact_slopes (d ι : Type*) [Fintype d] [Fintype ι] [DecidableEq d] [DecidableEq ι]
    (hκ : 0 < κ) (C : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧
      (∀ T ∈ window ι κ, ∀ P : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ, ‖P‖ ≤ C →
        ∀ i j, |slope T P i j| ≤ b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ T ∈ window ι κ, ∀ S ∈ window ι κ,
      ∀ P Q : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ, ‖P‖ ≤ C → ‖Q‖ ≤ C →
        ‖T-S‖ < δ → ‖P-Q‖ < δ → ∀ i j, |slope T P i j - slope S Q i j| ≤ ε := by
  let B := closedBall (0 : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ) C
  let f : Matrix ι ι ℂ × (Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ) → d → d → ℝ := fun z i j => slope z.1 z.2 i j
  have hw : IsCompact (window ι κ) := by
    refine Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_Icc, ?_⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨κ⁻¹, ?_⟩
    intro T hT
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_pos.mpr hκ).le
      (inverse_bounds hκ hT).1.posSemidef.nonneg, Algebra.algebraMap_eq_smul_one]
    exact hT.2
  let := FiniteDimensional.proper ℝ (Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ)
  have hb : IsCompact B := isCompact_closedBall _ _
  have hB : ∀ P : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ, ‖P‖ ≤ C → P ∈ B := by
    intro P h
    change dist P 0 ≤ C
    exact (dist_zero_right P).le.trans h
  have hf : ContinuousOn f (window ι κ ×ˢ B) := by
    intro z hz
    have hinv : ContinuousAt (fun X : Matrix ι ι ℂ => X⁻¹) z.1 := by
      apply continuousAt_matrix_inv
      simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (inverse_bounds hκ hz.1).1.det_pos.ne'
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have htr : Continuous (fun X : Matrix ι ι ℂ => X.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    exact htr.continuousAt.comp ((hinv.comp continuousAt_fst).fun_mul
      (continuousAt_snd.clm_apply continuousAt_const))
  obtain ⟨b, hbound⟩ := (hw.prod hb).exists_bound_of_continuousOn hf
  refine ⟨max b 0, le_max_right _ _, ?_, ?_⟩
  · intro T ht P hp i j
    exact ((norm_le_pi_norm (f (T,P) i) j).trans (norm_le_pi_norm (f (T,P)) i)).trans
      ((hbound (T,P) ⟨ht, hB P hp⟩).trans (le_max_left _ _))
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (Metric.uniformContinuousOn_iff (f := f) (s := window ι κ ×ˢ B)).mp
    ((hw.prod hb).uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨δ,hδ,?_⟩
  intro T ht S hs P Q hp hq ht' hp' i j
  have hh := hd (T,P) ⟨ht,hB P hp⟩
    (S,Q) ⟨hs,hB Q hq⟩
    (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨(dist_eq_norm T S).trans_lt ht', (dist_eq_norm P Q).trans_lt hp'⟩)
  rw [dist_eq_norm] at hh
  exact ((norm_le_pi_norm ((f (T,P) - f (S,Q)) i) j).trans
    (norm_le_pi_norm (f (T,P) - f (S,Q)) i)).trans hh.le

end MAKH.Sharp
