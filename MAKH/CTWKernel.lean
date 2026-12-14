module

public import MAKH.CTWLine
public import MAKH.ViscMatrix
public import MAKH.AlmostUnique

@[expose] public section

/-! The kernel of the canonical Laplacian, CTW Theorem 2.2 and §6.
The strong maximum argument starts with top forms in each center chart. -/

noncomputable section

open Filter Set Topology Metric Module Bundle MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The (1,1) component of dd^c/2, as a continuous bilinear form. -/
def direction (J : E → E →L[ℝ] E) (u : E → ℝ) (z : E) : Tensor E :=
  localForm J (fun _ => 0) u z

theorem direction_apply (J : E → E →L[ℝ] E) (u : E → ℝ) (z X Y : E) :
    direction J u z X Y = complexHessian J u z X Y := by
  simp [direction, localForm_apply]

theorem direction_skew (J : E → E →L[ℝ] E) (u : E → ℝ) (z X Y : E) :
    direction J u z X Y = -direction J u z Y X :=
  by
    rw [direction_apply,direction_apply]
    unfold complexHessian type11 ddc
    ring

theorem direction_type {J : E → E →L[ℝ] E} (u : E → ℝ) {z : E}
    (hjj : ∀ X, J z (J z X) = -X) (X Y : E) :
    direction J u z (J z X) (J z Y) = direction J u z X Y := by
  rw [direction_apply, direction_apply, complexHessian_J hjj]

variable [FiniteDimensional ℝ E]

/-- A nonnegative logarithmic variation yields a local elliptic subsolution,
including the real drift from the variation of the almost complex structure. -/
theorem variation_subsolution (hd : finrank ℝ E = 2*n)
    {J : E → E →L[ℝ] E} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (hJ : DifferentiableAt ℝ J z) (hjj : ∀ X, J z (J z X) = -X) (A : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J z X) (J z Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (J z X))
    {r : ℝ} (hr : 0 ≤ r)
    (he : LogVariation n A (direction J u z) ha (direction_skew J u z) r)
    {k K D : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hl : ∀ X, k * ‖X‖ ^ 2 ≤ A X (J z X))
    (hh : ∀ X, A X (J z X) ≤ K * ‖X‖ ^ 2)
    (hD : ‖fderiv ℝ J z‖ ≤ D) :
    SubsolutionAt u K⁻¹ ((2*n : ℝ)*k⁻¹) ((n : ℝ)*(D*(k⁻¹+k⁻¹))) z := by
  obtain ⟨T,hT⟩ := exists_metric_frame (J z) hjj A ha ht hp
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq (J z) hjj T)
    (frameJ_orthogonal (J z) hjj A ha T hT) hd
  have hej (i : Fin n) : T (e (.inr i)) = J z (T (e (.inl i))) := by
    rw [hb,frameJ_apply]
  have hts := hr.trans_eq ((logVariation_iff_trace _ hjj A _ ha ht hp _
    (direction_type u hjj) T hT e hb r).mp he)
  let X (i : Fin n) := T (e (.inl i))
  have hup (i : Fin n ⊕ Fin n) : ‖T (e i)‖ ^ 2 ≤ k⁻¹ := by
    have h := hl (T (e i))
    rw [hT, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow] at h
    rwa [← one_div, le_div_iff₀ hk, mul_comm]
  have hlo (v : E) : ‖T.symm v‖ ^ 2 ≤ K*‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hT, T.apply_symm_apply]
    exact hh v
  refine SubsolutionAt.of_directions (fun i => T (e i)) (∑ i, drift 0 J z (X i))
    (frame_rank T e hK hlo) ?_ ?_ ?_
  · have h := Finset.sum_le_card_nsmul Finset.univ _ k⁻¹ (fun i _ => hup i)
    simpa only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, two_mul] using h
  · refine (norm_sum_le _ _).trans ?_
    have h (i : Fin n) : ‖drift 0 J z (X i)‖ ≤ D*(k⁻¹+k⁻¹) := by
      refine (drift_bound hD _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (hup (.inl i)) ?_) ((norm_nonneg (fderiv ℝ J z)).trans hD))
      rw [show J z (X i) = T (e (.inr i)) from (hej i).symm]
      exact hup _
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => h i)
  · simp_rw [direction_apply] at hts
    have ht' := trace_projection (Γ := 0) (fun _ _ => rfl) hjj hu hJ X
    simp only [realHessian, zero_apply, map_zero, sub_zero, map_smul,
      smul_eq_mul, Finset.sum_add_distrib, X] at ht'
    rw [Fintype.sum_sum_type]
    simp_rw [hej]
    linarith only [hts, ht']

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}

/-- The actual logarithmic linearization at the background form ωg
applied to a potential η. No smoothness or elliptic conclusion is built in. -/
def Canonical (n : ℕ) (hw : IsPositiveForm J ωg) (η f : M → ℝ) : Prop :=
  ∀ p : M, LogVariation n (atCenter ωg p)
    (direction (inFrame J p) (localPotential E η p) (chartAt E p p))
    (center_skew hw p) (direction_skew _ _ _) (f p)

variable [IsManifold 𝓘(ℝ,E) ∞ M]
  {η f : M → ℝ} {hw : IsPositiveForm J ωg}

theorem exists_unique_canonical (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hωg : IsPositiveForm J ωg) (η : M → ℝ) :
    ∃! f : M → ℝ, Canonical n hωg η f := by
  have he (p : M) :=
    exists_unique_logVariation hd _ (frame_square hJ p (mem_extChartAt_target p))
      (atCenter ωg p) _ (center_skew hωg p) (center_type hωg p) (center_positive hωg p)
      (direction_skew (inFrame J p) (localPotential E η p) (chartAt E p p))
      (direction_type _ (frame_square hJ p (mem_extChartAt_target p)))
  choose f hf using fun p => (he p).exists
  exact ⟨f,hf, fun g hg => funext fun p => (he p).unique (hg p) (hf p)⟩

/-- Transport the differential, via pullback of exterior powers, from each
center to every point of an overlapping coordinate chart. -/
theorem canonical_chart (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η)
    (he : Canonical n hw η f) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    LogVariation n (inFrameForm ωg p z) (direction (inFrame J p) (localPotential E η p) z)
      (form_skew hw p z) (direction_skew _ _ _) (f ((extChartAt 𝓘(ℝ,E) p).symm z)) := by
  let q := (extChartAt 𝓘(ℝ,E) p).symm z
  have hq := mem_chart_source E q
  obtain ⟨g,hg,hv⟩ := he q
  refine ⟨g,hg,?_⟩
  filter_upwards [hv] with t ht
  refine realWedge_pull_smul _ _ _ _ _ _ _ _ (fderiv ℝ (changeChart E p q) z)
    ?_ (change_form p q hz hq ωg) ht
  intro X Y
  have hc := change_potential p q hz hq hu hJ ωg X Y
  rw [localForm_apply,localForm_apply,change_form p q hz hq ωg] at hc
  have hd := add_left_cancel hc
  simp only [add_apply, smul_apply, smul_eq_mul, direction_apply]
  rw [change_form p q hz hq ωg,hd]
  rfl


/-- On a compact connected almost Hermitian manifold, a nonnegative
canonical Laplacian forces the potential to be constant. -/
theorem canonical_maximum [CompactSpace M] [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η f)
    (hf : ∀ x, 0 ≤ f x) : ∃ c : ℝ, ∀ x, η x = c := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuous.continuousOn
  refine ⟨η x,maximum_manifold (E := E) hu.continuous ?_ (fun y => hx (mem_univ y))⟩
  intro p
  let s := (extChartAt 𝓘(ℝ,E) p).target
  have hs : IsOpen s := by simpa [s,mfld_simps] using (chartAt E p).open_target
  have hps : chartAt E p p ∈ s := mem_extChartAt_target p
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hps)
  have hcomp := isCompact_closedBall (chartAt E p p) r
  have hj : ContDiffOn ℝ 1 (inFrame J p) s := (hJ.1 p).of_le (by simp)
  have hup : ContDiffOn ℝ 2 (localPotential E η p) s :=
    potential_smoothOn hu p (by simp [s,mfld_simps])
  have hz (z X Y : E) :
      localForm (inFrame J p) (inFrameForm ωg p) (fun _ => 0) z X Y =
        inFrameForm ωg p z X Y := by
    rw [localForm_apply]
    have hc : dc (inFrame J p) (fun _ => 0) = 0 := by ext y u; simp [dc]
    simp [complexHessian,type11,ddc,hc]
  obtain ⟨k,K,hk,hK,hb⟩ := localForm_bounds (u := fun _ => 0) hcomp
    (fun _ ht => hs.contDiffOn_iff.mp hj (hrsub ht))
    (fun _ ht => (hw.1 p).continuousOn.continuousAt (hs.mem_nhds (hrsub ht)))
    (fun _ _ => contDiffAt_const) (by
      intro y hy X hX
      rw [hz]
      exact inFrameForm_positive hw p (hrsub hy) X hX)
  simp_rw [hz] at hb
  obtain ⟨D,hD⟩ := hcomp.bddAbove_image
    (((hj.fderiv_of_isOpen (m := 0) hs (by simp)).continuousOn.norm).mono hrsub)
  refine ⟨ball (chartAt E p p) r, K⁻¹, ((2*n : ℝ)*k⁻¹), ((n : ℝ)*(D*(k⁻¹+k⁻¹))),
    isOpen_ball, mem_ball_self hr, hup.mono (ball_subset_closedBall.trans hrsub),
    inv_pos.mpr hK, ?_⟩
  intro y hy
  have hy' := ball_subset_closedBall hy
  have hys := hrsub hy'
  exact variation_subsolution hd (hs.contDiffOn_iff.mp hup hys)
    (hs.contDiffOn_iff.mp hj hys).differentiableAt_one (frame_square hJ p hys) _
    (form_skew hw p y) (form_type hw p hys) (inFrameForm_positive hw p hys)
    (hf _) (canonical_chart hJ hu he p hys) hk hK (fun X => (hb y hy' X).1)
    (fun X => (hb y hy' X).2) (hD ⟨y,hy',rfl⟩)

/-- The mean-zero condition kills the kernel for any probability law,
in particular the normalized Gauduchon volume when it is available. -/
theorem normalized_kernel [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η 0)
    (hm : (∫ x, η x ∂μ) = 0) : η = 0 := by
  obtain ⟨c,hc⟩ := canonical_maximum hd hJ hu he (fun _ => le_rfl)
  simp_rw [hc] at hm
  simp at hm
  exact funext fun x => (hc x).trans hm


theorem canonical_constant (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (c : ℝ) : Canonical n hω (fun _ => c) 0 := by
  intro p
  have hj := frame_square hJ p (mem_extChartAt_target p)
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj (atCenter ωg p) (center_skew hω p)
    (center_type hω p) (center_positive hω p)
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T)
    (frameJ_orthogonal _ hj _ (center_skew hω p) T hT) hd
  apply (logVariation_iff_trace _ hj (atCenter ωg p) _ (center_skew hω p)
    (center_type hω p) (center_positive hω p) _ (direction_type _ hj) T hT e hb _).mpr
  have hc : dc (inFrame J p) (localPotential E (fun _ => c) p) = 0 := by
    ext y v
    simp [dc,localPotential,Function.comp_def]
  simp [direction_apply, complexHessian,type11,ddc,hc]

theorem kernel_iff_constant [CompactSpace M] [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) :
    Canonical n hω η 0 ↔ ∃ c : ℝ, ∀ x, η x = c := by
  refine ⟨fun he => canonical_maximum hd hJ hu he (fun _ => le_rfl),?_⟩
  rintro ⟨c,hc⟩
  rw [funext hc]
  exact canonical_constant hd hJ hω c

theorem nonnegative_range_zero [CompactSpace M] [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η f)
    (hf : ∀ x, 0 ≤ f x) : f = 0 := by
  obtain ⟨c,hc⟩ := canonical_maximum hd hJ hu he hf
  rw [funext hc] at he
  exact (exists_unique_canonical hd hJ hw _).unique he (canonical_constant hd hJ hw c)

end MAKH.CTW
