module

public import MAKH.TwoPointTrace
public import MAKH.AlmostRatio
public import MAKH.ViscDensity

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open MAKH.Strong MAKH.Chart MAKH.AH MAKH.Intrinsic MAKH.CTW
variable [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

omit [MeasurableSpace M] [BorelSpace M] in
private theorem background_line (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (t : ℝ) :
    ∃ G : M → ℝ, Continuous G ∧ ∀ p,
      realWedge (atCenter χ p+|t| • atCenter ωg p)
      (line_skew (center_skew hχ p) (center_skew hw p) |t|) ^ n =
      Real.exp (G p) • realWedge (atCenter χ p) (center_skew hχ p) ^ n := by
  let w : TwoField E M := χ + |t| • ωg
  have hr (p : M) : inFrameForm w p = inFrameForm χ p + |t| • inFrameForm ωg p := by
    funext z
    ext X Y
    rfl
  have h : IsPositiveForm J w := by
    refine ⟨fun p => ?_,?_,?_,?_⟩
    · rw [hr]
      exact (hχ.1 p).add ((hw.1 p).const_smul |t|)
    · intro p X Y
      change χ p X Y + |t| * ωg p X Y = -(χ p Y X + |t| * ωg p Y X)
      rw [hχ.2.1 p X Y,hw.2.1 p X Y]
      ring
    · intro p X Y
      change χ p (J p X) (J p Y) + |t| * ωg p (J p X) (J p Y) =
        χ p X Y + |t| * ωg p X Y
      rw [hχ.2.2.1,hw.2.2.1]
    · intro p X hX
      exact add_pos_of_pos_of_nonneg (hχ.2.2.2 p X hX)
        (mul_nonneg (abs_nonneg _) (hw.2.2.2 p X hX).le)
  obtain ⟨G,hG⟩ := (background_ratio hd hj h hχ).exists
  refine ⟨G,(background_ratio_smooth hd hj h hχ hG).continuous,?_⟩
  intro p
  exact hG p

/-- The trace of the two background forms is measurable. We take right
difference quotients of globally defined smooth log-volume ratios. -/
theorem measurable_background_trace (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) {f : M → ℝ}
    (hf : ∀ p, LogVariation n (atCenter χ p) (atCenter ωg p)
      (center_skew hχ p) (center_skew hw p) (f p)) :
    Measurable f := by
  choose G hc hG using background_line hd hj hw hχ
  refine measurable_of_tendsto_metrizable' (f:=fun t : ℝ => fun p => t⁻¹ * (G t p-G 0 p))
    (𝓝[>] 0) (fun t => (continuous_const.mul ((hc t).sub (hc 0))).measurable) ?_
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨q,hq,he⟩ := hf p
  have hne := realWedge_power_ne_zero hd _ (frame_square hj p (mem_extChartAt_target p))
    _ (center_skew hχ p) (center_type hχ p) (center_positive hχ p)
  have eq : ∀ᶠ t in 𝓝 0, 0 ≤ t → q t = G t p := by
    filter_upwards [he] with t ht ht'
    have h := hG t p
    simp only [abs_of_nonneg ht'] at h
    exact Real.exp_injective (smul_left_injective ℝ hne (ht.symm.trans h))
  apply hq.tendsto_slope_zero_right.congr'
  filter_upwards [nhdsWithin_le_nhds eq,self_mem_nhdsWithin] with t ht ht'
  rw [zero_add,eq.self_of_nhds le_rfl,ht (show 0 < t from ht').le]
  rfl

theorem measurable_trace (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ f : M → ℝ}
    (ht : TraceDensity n hw hχ φ τ) (hf : Canonical n hχ φ f) (hc : Continuous f) :
    Measurable τ := by
  suffices h : Measurable (τ - f) by simpa using h.add hc.measurable
  apply measurable_background_trace hd hj hw hχ
  intro x
  have hJ := frame_square hj x (mem_extChartAt_target x)
  let j := inFrame J x (chartAt E x x)
  obtain ⟨T,hT⟩ := exists_metric_frame j hJ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ T)
    (frameJ_orthogonal j hJ _ (center_skew hχ x) T hT) hd
  have ht' := (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
    (potentialForm_type φ _ _ x hJ (center_type hw x)) T hT e he _).mp (ht x)
  have hf' := (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) _ (direction_type _ hJ) T hT e he _).mp (hf x)
  apply (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) _ (center_type hw x) T hT e he _).mpr
  rw [Pi.sub_apply,ht',hf',← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [potentialForm_apply,direction_apply,add_sub_cancel_right]

end MAKH.TwoPoint


