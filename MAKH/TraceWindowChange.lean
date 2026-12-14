module

public import MAKH.FrameTrace
public import MAKH.TraceConverseSmooth
public import MAKH.FrameData

@[expose] public section
open Matrix Set Metric Bundle MAKH.Intrinsic MAKH.Strong MAKH.AH MAKH.CTW MAKH.TwoPoint Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff
noncomputable section
namespace MAKH.Frozen
variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] {n : ℕ}
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}


omit [Fintype d] [DecidableEq d] [CompactSpace M] in
/-- Transport the intrinsic trace through the chart transition, before
choosing a unitary frame. Only C² regularity of the potential is used. -/
theorem trace_in_chart (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) 2 φ) (ht : TraceDensity n hw hχ φ τ)
    (p : M) {z : V} (hz : z ∈ (extChartAt 𝓘(ℝ,V) p).target) :
    LogVariation n (inFrameForm χ p z)
      (localForm (inFrame J p) (inFrameForm ωg p) (localPotential V φ p) z)
      (form_skew hχ p z) (localForm_skew (form_skew hw p z))
      (τ ((extChartAt 𝓘(ℝ,V) p).symm z)) := by
  let q := (extChartAt 𝓘(ℝ,V) p).symm z
  have hq := mem_chart_source V q
  obtain ⟨f,hf,he⟩ := ht q
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with t h
  refine realWedge_pull_smul _ _ _ _ _ _ _ _ (fderiv ℝ (changeChart V p q) z)
    ?_ (change_form p q hz hq χ) h
  intro X Y
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [change_form p q hz hq χ,change_potential p q hz hq hφ hj ωg]
  rfl

omit [Fintype d] [DecidableEq d] [CompactSpace M] in
/-- A pointwise intrinsic trace bound applies on every chart, including
at points distinct from the chart centre. -/
theorem traceAtMost_of_density (hd : Module.finrank ℝ V = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ : M → ℝ} {T : ℝ}
    (hφ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) 2 φ) (ht : TraceDensity n hw hχ φ τ)
    (p : M) {z : V} (hz : z ∈ (extChartAt 𝓘(ℝ,V) p).target)
    (hτ : τ ((extChartAt 𝓘(ℝ,V) p).symm z) ≤ T) :
    TraceAtMost n (inFrame J p z)
      (localForm (inFrame J p) (inFrameForm ωg p) (localPotential V φ p) z)
      (inFrameForm χ p z) T := by
  let j := inFrame J p z
  have hJ := frame_square hj p hz
  have hb := form_skew hχ p z
  have ht' := form_type hχ p hz
  have hp := inFrameForm_positive hχ p hz
  obtain ⟨U,hU⟩ := exists_metric_frame j hJ _ hb ht' hp
  have ho := frameJ_orthogonal j hJ _ hb U hU
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ U) ho hd
  have hi := (logVariation_iff_trace j hJ _ _ hb ht' hp
    (localForm_skew (form_skew hw p z)) (localForm_type hJ (form_type hw p hz))
    U hU e he _).mp (trace_in_chart hj hφ ht p hz)
  refine ⟨fun i => U (e (.inl i)),?_,hi.symm.trans_le hτ⟩
  rw [entries_eq_frame, frameMatrix, pull_metric j _ ht' U hU, fundamental_matrix _ ho e he]

omit [Fintype d] [DecidableEq d] in
theorem trace_le_of_sup (hd : Module.finrank ℝ V = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ : M → ℝ} {T : ℝ}
    (hφ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ φ) (ht : TraceDensity n hw hχ φ τ)
    (hτ : (⨆ x, τ x) ≤ T) (x : M) : τ x ≤ T := by
  let : Nonempty M := ⟨x⟩
  exact ((trace_sup_attained hd hj hφ ht).2 (mem_range_self x)).trans hτ

end MAKH.Frozen
