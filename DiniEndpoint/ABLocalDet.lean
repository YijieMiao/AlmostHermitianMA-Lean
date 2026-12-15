module

public import DiniEndpoint.ABLocalDensity
public import MAKH.FrameLocal

/-! Local determinant identities in the moving complex coordinate frame. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff ComplexOrder

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong MAKH.Frozen

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R : ℝ} {Q : ℕ → E → ℝ} {u F : M → ℝ} {b : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

def chartMatrix (J : EndField E M) (ωg : TwoField E M) (o : M)
    (v : Fin n → E) (u : M → ℝ) (z : E) :=
  entries (inFrame J o z) (chartForm J ωg o u z) v

/-- Evaluate the logarithmic volume equation in a fixed list of chart vectors. -/
theorem chart_logdet (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hs : solution n hw hχ u F b)
    {z : E} (hz : z ∈ (chartAt E o).target)
    (v : Fin n → E) (hv : (entries (inFrame J o z) (inFrameForm χ o z) v).det ≠ 0) :
    Real.log (chartMatrix J ωg o v u z).det.re =
      F ((chartAt E o).symm z) + b + Real.log (entries (inFrame J o z) (inFrameForm χ o z) v).det.re := by
  have hz' : z ∈ (extChartAt I₀ o).target := by simpa [mfld_simps] using hz
  have hj := frame_square hJ o hz'
  obtain ⟨hpos,heq⟩ := change_equation hd _ hj _ _
    (localForm_skew (form_skew hw o z)) (localForm_type hj (form_type hw o hz'))
    (local_positive hJ hs o hz') (form_skew hχ o z) (form_type hχ o hz')
    (inFrameForm_positive hχ o hz') v hv (Real.exp (F ((chartAt E o).symm z) + b))
  have he := heq.mp (local_equation hJ hs o hz')
  have hχ' := (change_equation hd _ hj _ _
    (form_skew hχ o z) (form_type hχ o hz') (inFrameForm_positive hχ o hz')
    (form_skew hχ o z) (form_type hχ o hz') (inFrameForm_positive hχ o hz') v hv 1).1
  have hp := (Complex.pos_iff.mp hχ'.det_pos).1
  unfold chartMatrix chartForm
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]

theorem chart_increment (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {U A : ℕ → M → ℝ} (hs : ∀ i, solution n hw hχ (U i) (A i) b)
    {z : E} (hz : z ∈ (chartAt E o).target) (v : Fin n → E)
    (hv : (entries (inFrame J o z) (inFrameForm χ o z) v).det ≠ 0) (i : ℕ) :
    A (i+1) ((chartAt E o).symm z) - A i ((chartAt E o).symm z) =
      Real.log (chartMatrix J ωg o v (U (i+1)) z).det.re -
      Real.log (chartMatrix J ωg o v (U i) z).det.re := by
  rw [chart_logdet hd hJ (hs (i+1)) hz v hv,chart_logdet hd hJ (hs i) hz v hv]
  ring

/-- The fixed columns can be chosen using the base solution instead of χ. -/
theorem columns_near (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hs : solution n hw hχ u F b) (v : Fin n → E)
    (hv : entries (inFrame J o (chartAt E o o)) (potentialForm u (inFrame J) (atCenter ωg) o) v = 1) :
    ∃ r > 0, ∀ z ∈ closedBall (chartAt E o o) r,
      (entries (inFrame J o z) (inFrameForm χ o z) v).det ≠ 0 := by
  let x := chartAt E o o
  have hj := frame_square hJ o (mem_extChartAt_target o)
  have hχ' := (change_equation hd _ hj _ _ (center_skew hχ o)
    (center_type hχ o) (center_positive hχ o)
    (potentialForm_skew u _ _ o (center_skew hw o))
    (potentialForm_type u _ _ o hj (center_type hw o)) (hs.2.2.1 o)
    v (by change (entries (inFrame J o x) _ v).det ≠ 0; unfold x; rw [hv]; simp) 1).1
  have hn : (entries (inFrame J o x) (inFrameForm χ o x) v).det ≠ 0 := hχ'.det_pos.ne'
  have ho : IsOpen (extChartAt I₀ o).target := by simpa [mfld_simps] using (chartAt E o).open_target
  have hc := (entries_cont hJ hχ o v).continuousAt (ho.mem_nhds (mem_extChartAt_target o))
  have hdc : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) := continuous_id.matrix_det
  exact nhds_basis_closedBall.mem_iff.mp ((hdc.continuousAt.comp hc).eventually_ne hn)

def chartRadius (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M]
    (o : M) (R : ℝ) (p : M) : ℝ := by
  classical
  exact if p ∈ (chartAt E o).source then dist (chartAt E o p) (chartAt E o o) else R

omit [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)] in
theorem off_increment (hR : 0 < R) (hf : Fits E o R)
    (u : M → ℝ) (Q : ℕ → E → ℝ) (i : ℕ) (p : M)
    (hp : radius R i ≤ chartRadius E o R p) :
    normalized u o R Q (i+1) =ᶠ[𝓝 p] fun q => normalized u o R Q i q +
      (normalized u o R Q (i+1) p - normalized u o R Q i p) := by
  by_cases hs : p ∈ (chartAt E o).source
  · rw [chartRadius,ite_eq_left hs,dist_eq_norm] at hp
    have hc : ContinuousAt (fun q => ‖chartAt E o q - chartAt E o o‖) p :=
      ((chartAt E o).continuousAt hs).sub continuousAt_const |>.norm
    have ht : 3/4 * radius R i < ‖chartAt E o p - chartAt E o o‖ :=
      by linarith only [hp,radius_pos hR i]
    filter_upwards [(chartAt E o).open_source.mem_nhds hs,hc.eventually (lt_mem_nhds ht)] with q hq hq'
    have he := increment u o R Q i p q
    rw [correction,ite_eq_left hq,bumpTerm_far hR _ _ (le_of_lt hq'),
        correction,ite_eq_left hs,bumpTerm_far hR _ _ ht.le] at he
    simp only [centered,Pi.sub_apply] at he
    linarith only [he]
  · apply normalized_outside hR hf
    rintro ⟨z,hz,rfl⟩
    exact hs ((chartAt E o).map_target (hf (closedBall_subset_closedBall (radius_mem hR i).2 hz)))

end MAKH.ABSharp
