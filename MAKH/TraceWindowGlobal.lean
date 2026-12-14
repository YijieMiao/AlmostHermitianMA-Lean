module

public import MAKH.TraceWindowAlgebra

@[expose] public section
open Matrix Set Metric Bundle MAKH.Intrinsic MAKH.Strong MAKH.AH MAKH.CTW MAKH.TwoPoint Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff
noncomputable section
namespace MAKH.Frozen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}


set_option maxHeartbeats 1200000 in
/-- Uniform ellipticity for actual normalized C² solutions. The window is
chosen before the potential, density, normalization and trace function.
The upper bound on the trace is relative to χ, the window to ωg. -/
theorem window_of_trace (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → TraceDensity n hw hχ φ τ → (∀ x, τ x ≤ T) →
      EllipticWindow J ωg κ φ := by
  rcases isEmpty_or_nonempty M with h|h
  · exact ⟨1/2, by norm_num, by norm_num, fun _ _ _ _ _ _ _ _ x => isEmptyElim x⟩
  obtain ⟨C,_,hb⟩ := density_bounds hd hJ hw hχ K
  obtain ⟨D,_,hcomp⟩ := uniform_compare hJ hχ hw
  let T' := max 1 T
  let t := max 1 (T'*((n:ℝ)*D))
  obtain ⟨κ,hκ,hκ',hwin⟩ := uniform_ellipticity (ι:=Fin n) (Real.exp_pos (-C))
    (show 0 < t by unfold t; positivity)
  refine ⟨κ,hκ,hκ',?_⟩
  intro φ F b τ hs hF ht hτ x X Y
  let j := inFrame J x (chartAt V x x)
  let A := potentialForm φ (inFrame J) (atCenter ωg) x
  let B := atCenter ωg x
  let D₀ := atCenter χ x
  have hz := mem_extChartAt_target (I:=𝓘(ℝ,V)) x
  have hj : ∀ Z, j (j Z) = -Z := frame_square hJ x hz
  have hta := potentialForm_type φ (inFrame J) (atCenter ωg) x hj (center_type hw x)
  have ha := potentialForm_skew φ (inFrame J) _ x (center_skew hw x)
  have hp := hs.2.2.1 x
  have htb := center_type hw x
  obtain ⟨U,hU⟩ := exists_metric_frame j hj _ (center_skew hw x) htb (center_positive hw x)
  have ho := frameJ_orthogonal j hj _ (center_skew hw x) U hU
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hj U) ho hd
  have hunit : frameMatrix j B U e = 1 := by
    rw [frameMatrix,pull_metric j B htb U hU,fundamental_matrix _ ho e he]
  obtain ⟨f,hf,_,hwe⟩ := (hb φ F b hs hF).2 x
  have hdet := (realWedge_equation j hj A ha hta U e he hp B
    (center_skew hw x) htb (center_positive hw x) f).mp hwe
  rw [hunit, det_one,mul_one] at hdet
  have lower : Real.exp (-C) ≤ (frameMatrix j A U e).det.re := by
    rw [hdet,Complex.ofReal_re]
    exact hf
  have htc : TraceAtMost n j A D₀ T' :=
    traceAtMost_of_density hd hJ hs.1 ht x hz ((hτ _).trans (le_max_right _ _))
  let v := fun i => U (e (.inl i))
  have hcomp' (Z : V) : D₀ Z (j Z) ≤ D * B Z (j Z) := by
    let z := extChartAt 𝓘(ℝ,V) x x
    change χ _ (Riemannian.chartTangent x z Z)
      (Riemannian.chartTangent x z (inFrame J x z Z)) ≤
      D * ωg _ (Riemannian.chartTangent x z Z)
        (Riemannian.chartTangent x z (inFrame J x z Z))
    rw [frame_intertwines J x hz]
    exact hcomp _ _
  have htr : (entries j D₀ v).trace.re ≤ n*D := by
    rw [trace_entries]
    calc
      _ ≤ ∑ i, D * B (v i) (j (v i)) := Finset.sum_le_sum fun i _ => hcomp' _
      _ = _ := by
        rw [← Finset.mul_sum,← trace_entries,
          show entries j B v = 1 from (entries_eq_frame j B U e).trans hunit]
        simp [Matrix.trace, mul_comm]
  have ht' := chart_trace hd j hj A D₀ ha hta hp (center_skew hχ x)
    (center_type hχ x) (center_positive hχ x) htc v
  rw [show entries j A v = frameMatrix j A U e from entries_eq_frame j A U e] at ht'
  have ht0 : 0 ≤ T' := zero_le_one.trans (le_max_left _ _)
  have hu := hwin _ (frameMatrix_posDef j hj A ha hta U e he hp) lower
    (ht'.trans ((mul_le_mul_of_nonneg_left htr ht0).trans (le_max_right _ _)))
  exact bounds_in_frame j hj A B hta htb U e he hunit hu.1 hu.2 X

/-- Original smooth formulation with the supremum trace hypothesis. -/
theorem window_of_sup_trace (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K) → TraceDensity n hw hχ φ τ →
      (⨆ x, τ x) ≤ T → EllipticWindow J ωg κ φ := by
  obtain ⟨κ,hκ,hκ',h⟩ := window_of_trace hd hJ hw hχ K T
  exact ⟨κ,hκ,hκ',fun φ F b τ hs hφ hF ht hτ =>
    h φ F b τ hs hF ht (trace_le_of_sup hd hJ hφ ht hτ)⟩

/-- The two-sided estimate against χ admits a common constant with
other bounds, by arbitrary enlargement of the threshold. -/
theorem reference_of_trace (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K T : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ C ≥ L,
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → TraceDensity n hw hχ φ τ → (∀ x, τ x ≤ T) →
      ReferenceBounds J ωg χ C φ := by
  obtain ⟨κ,hκ,_,h⟩ := window_of_trace hd hJ hw hχ K T
  obtain ⟨L,hL,hl⟩ := reference_of_window hJ hw hχ hκ
  exact ⟨L,hL,fun C hC φ F b τ hs hF ht hτ => hl C hC φ (h φ F b τ hs hF ht hτ)⟩

end MAKH.Frozen
