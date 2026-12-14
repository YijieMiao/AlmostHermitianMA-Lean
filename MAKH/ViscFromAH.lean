module

public import MAKH.ViscMatrix
public import MAKH.Viscosity

@[expose] public section

/-! Non-vacuity of the viscosity identification in MA Corollary 4.2.
The proof works on every overlap of every real chart. -/

noncomputable section
open Bundle Filter Topology Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder

namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 460000

/-- At an upper contact the matrix of the touched function is bounded
above by the test matrix. Positivity is not needed for this comparison. -/
theorem testMatrix_mono_at_max (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (p : M) {z : E} (hz : z ∈ (extChartAt I₀ p).target)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, e (.inr i) = frameJ T (inFrame J p z) (e (.inl i)))
    {u v : E → ℝ} (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (hm : IsLocalMax (u - v) z) :
    testMatrix J ωg p z u T e ≤ testMatrix J ωg p z v T e := by
  apply matrix_order_of_quadratic (testMatrix_hermitian hj hw p hz _ T e)
    (testMatrix_hermitian hj hw p hz _ T e)
  intro a
  obtain ⟨X,rfl⟩ := coordinates_surjective e a
  have hs := frame_square hj p hz
  have ht := form_type hw p hz
  have hd := ((hj.1 p).contDiffAt (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have h := Chart.complexHessian_nonpos hs (hu.sub hv) hd hm (T X)
  rw [Chart.complexHessian_sub hu hv hd] at h
  unfold testMatrix
  rw [frameMatrix_eval _ hs _ (localForm_type hs ht) T e hb,
    frameMatrix_eval _ hs _ (localForm_type hs ht) T e hb]
  change localForm _ _ _ _ _ _ ≤ localForm _ _ _ _ _ _
  rw [localForm_apply,localForm_apply]
  exact add_le_add le_rfl (sub_nonpos.mp h)

variable [FiniteDimensional ℝ E]
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ F : M → ℝ} {b : ℝ}

/-- Every classical pair satisfies the upper and lower tests of §4.4,
including singular semipositive lower tests. -/
theorem solution_viscosity (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hs : solution n hw hχ φ F b) :
    viscosity n hw hχ φ F b := by
  apply (viscosity_iff_matrix hd hj hw hχ φ F b).mpr
  refine ⟨hs.1.continuous,hs.2.1,?_⟩
  intro p z hz T e he q hq
  let u := localPotential E φ p
  have hu : ContDiffAt ℝ 2 u z :=
    (potential_smoothOn hs.1 p (by simp [mfld_simps] :
      (extChartAt I₀ p).target ⊆ (chartAt E p).target)).contDiffAt (extChartAt_target_mem_nhds' hz)
  have hf := frame_square hj p hz
  have hp : (testMatrix J ωg p z u T e).PosDef :=
    frameMatrix_posDef _ hf _ (localForm_skew (form_skew hw p z))
      (localForm_type hf (form_type hw p hz)) T e he (local_positive hj hs p hz)
  have hdet := (testDensity_ratio_iff hj hw hχ p hz u T e he _).mp (local_equation hj hs p hz)
  have hden := (Complex.pos_iff.mp (referenceMatrix_posDef hj hχ p hz T e he).det_pos).1
  have heq := (div_eq_iff hden.ne').mp hdet
  rw [← heq]
  constructor
  · intro hm
    have hl := testMatrix_mono_at_max hj hw p hz T e he hu hq hm
    have hpos : (testMatrix J ωg p z q T e).PosDef := by
      simpa using hp.add_posSemidef (Matrix.le_iff.mp hl)
    exact ⟨hpos.posSemidef,det_mono_pos hp hl⟩
  · intro hm hc
    by_cases hzero : (testMatrix J ωg p z q T e).det = 0
    · rw [hzero,Complex.zero_re]
      exact (Complex.pos_iff.mp hp.det_pos).1.le
    have hm' : IsLocalMax (q-u) z := by
      change IsLocalMax (fun y => q y - localPotential E φ p y) z
      simpa only [Pi.sub_apply,neg_sub] using hm.neg
    exact det_mono_pos (hc.posDef_iff_det_ne_zero.mpr hzero)
      (testMatrix_mono_at_max hj hw p hz T e he hq hu hm')

/-- On the compact connected manifold, if a classical pair exists,
the normalized viscosity pairs coincide with the normalized classical pairs. -/
theorem viscosity_iff_solution_of_exists [CompactSpace M] [ConnectedSpace M]
    (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hex : ∃ u c, solution n hw hχ u F c) :
    viscosity n hw hχ φ F b ↔ solution n hw hχ φ F b := by
  refine ⟨?_,solution_viscosity hd hj⟩
  intro hv
  obtain ⟨u,c,hs⟩ := hex
  obtain ⟨rfl,rfl⟩ := viscosity_unique hd hj hs hv
  exact hs

end MAKH.AH
