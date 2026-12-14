module

public import MAKH.StrongDensity
public import MAKH.IntrinsicDensity

@[expose] public section

noncomputable section

namespace MAKH.Strong

open MAKH.Intrinsic Module Chart Metric Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {J : E → E →L[ℝ] E} {ω : E → Tensor E} {u v : E → ℝ}

/-- Local representative of the full real form, with arbitrary background. -/
def localForm (J : E → E →L[ℝ] E) (ω : E → Tensor E) (u : E → ℝ) (z : E) : Tensor E :=
  ω z + (deformedForm J u z - fundamental (J z))

theorem localForm_apply (z X Y : E) :
    localForm J ω u z X Y = ω z X Y + complexHessian J u z X Y := by
  change ω z X Y + (deformedForm J u z X Y - ⟪J z X,Y⟫) = _
  rw [deformedForm_apply, add_sub_cancel_left]

theorem localForm_skew {z : E} (hs : ∀ X Y, ω z X Y = -ω z Y X) (X Y : E) :
    localForm J ω u z X Y = -localForm J ω u z Y X := by
  rw [localForm_apply, localForm_apply, hs]
  unfold complexHessian type11 ddc
  ring

theorem localForm_type {z : E} (hjj : ∀ X, J z (J z X) = -X)
    (ht : ∀ X Y, ω z (J z X) (J z Y) = ω z X Y) (X Y : E) :
    localForm J ω u z (J z X) (J z Y) = localForm J ω u z X Y := by
  rw [localForm_apply, localForm_apply, ht, complexHessian_J hjj]

private theorem diagonal_continuous {p : E × E} (hJ : ContDiffAt ℝ 1 J p.1)
    (hω : ContinuousAt ω p.1) (hu : ContDiffAt ℝ 2 u p.1) :
    ContinuousAt (fun q : E × E ↦ localForm J ω u q.1 q.2 (J q.1 q.2)) p := by
  have hdc : ContDiffAt ℝ 1 (dc J u) p.1 :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_comp hJ).neg
  have hD : ContinuousAt (fderiv ℝ (dc J u) ∘ Prod.fst) p :=
    (hdc.fderiv_right (m := 0) (by simp)).continuousAt.comp continuousAt_fst
  have hf : ContinuousAt (J ∘ Prod.fst) p := hJ.continuousAt.comp continuousAt_fst
  have hw : ContinuousAt (ω ∘ Prod.fst) p := hω.comp continuousAt_fst
  have hX : ContinuousAt (fun q : E × E ↦ q.2) p := continuousAt_snd
  have hY := hf.clm_apply hX
  have hZ := hf.clm_apply hY
  simp only [localForm_apply, complexHessian, type11, ddc]
  exact ((hw.clm_apply hX).clm_apply hY).add
    ((((((hD.clm_apply hX).clm_apply hY).sub ((hD.clm_apply hY).clm_apply hX)).add
      (((hD.clm_apply hY).clm_apply hZ).sub ((hD.clm_apply hZ).clm_apply hY))).div_const
        2).div_const 2)

variable [FiniteDimensional ℝ E] {n : ℕ}

/-- Positive definiteness and continuity give both uniform metric bounds
on a compact subset of a coordinate chart. -/
theorem localForm_bounds {t : Set E} (ht : IsCompact t)
    (hJ : ∀ z ∈ t, ContDiffAt ℝ 1 J z)
    (hω : ∀ z ∈ t, ContinuousAt ω z) (hu : ∀ z ∈ t, ContDiffAt ℝ 2 u z)
    (hp : ∀ z ∈ t, ∀ X, X ≠ 0 → 0 < localForm J ω u z X (J z X)) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ z ∈ t, ∀ X,
      k*‖X‖^2 ≤ localForm J ω u z X (J z X) ∧
      localForm J ω u z X (J z X) ≤ K*‖X‖^2 := by
  let Q := fun p : E × E ↦ localForm J ω u p.1 p.2 (J p.1 p.2)
  let S := t ×ˢ sphere (0:E) 1
  have hcomp : IsCompact S := ht.prod (isCompact_sphere _ _)
  have hc : ContinuousOn Q S := fun p h ↦
    (diagonal_continuous (p := p) (hJ p.1 h.1) (hω p.1 h.1) (hu p.1 h.1)).continuousWithinAt
  have hpos (p : E × E) (h : p ∈ S) : 0 < Q p := by
    apply hp p.1 h.1
    intro he
    have hx := h.2
    simp [he] at hx
  have hExt : ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ p ∈ S, k ≤ Q p ∧ Q p ≤ K := by
    by_cases he : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := hcomp.exists_isMinOn he hc
      obtain ⟨q,hq,hM⟩ := hcomp.exists_isMaxOn he hc
      exact ⟨_, _, hpos p hp, hpos q hq, fun _ h ↦ ⟨hm h,hM h⟩⟩
    · exact ⟨1,1,one_pos,one_pos,fun p h ↦ (he ⟨p,h⟩).elim⟩
  obtain ⟨k,K,hk,hK,hb⟩ := hExt
  refine ⟨k,K,hk,hK,fun z hz X ↦ ?_⟩
  by_cases hx : X = 0
  · simp [hx]
  let Y := ‖X‖⁻¹ • X
  have hY : Y ∈ sphere (0:E) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  have h := hb (z,Y) ⟨hz,hY⟩
  have he : localForm J ω u z X (J z X) = Q (z,Y) * ‖X‖^2 := by
    have hx' : ‖X‖ • Y = X := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) X
    conv => lhs; rw [← hx']
    simp only [map_smul, smul_apply, smul_eq_mul, Q]
    ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (sq_nonneg _), mul_le_mul_of_nonneg_right h.2
    (sq_nonneg _)⟩

/-- Local equation and admissibility for a pair of potentials. The
background need not be the Euclidean form in these coordinates. -/
def EqualVolumeOn (n : ℕ) (s : Set E) (J : E → E →L[ℝ] E) (ω : E → Tensor E)
    (u v : E → ℝ) : Prop :=
  ContDiffOn ℝ 1 J s ∧ ContinuousOn ω s ∧ ContDiffOn ℝ 2 u s ∧ ContDiffOn ℝ 2 v s ∧
  (∀ z ∈ s, ∀ X, J z (J z X) = -X) ∧
  (∀ z ∈ s, ∀ X Y, ω z (J z X) (J z Y) = ω z X Y) ∧
  (∀ z ∈ s, ∀ X, X ≠ 0 → 0 < localForm J ω u z X (J z X)) ∧
  (∀ z ∈ s, ∀ X, X ≠ 0 → 0 < localForm J ω v z X (J z X)) ∧
  ∃ hs : ∀ z ∈ s, ∀ X Y, ω z X Y = -ω z Y X, ∀ z (hz : z ∈ s),
    realWedge (localForm J ω u z) (localForm_skew (hs z hz)) ^ n =
      realWedge (localForm J ω v z) (localForm_skew (hs z hz)) ^ n

/-- From the nonlinear equation for two C² potentials to a local elliptic
inequality for their difference. Every coefficient bound is derived here. -/
theorem local_comparison (hd : finrank ℝ E = 2*n) (hs : IsOpen s)
    (h : EqualVolumeOn n s J ω u v) {x : E} (hx : x ∈ s) :
    ∃ (t : Set E) (l L B : ℝ), IsOpen t ∧ x ∈ t ∧ ContDiffOn ℝ 2 (u-v) t ∧ 0 < l ∧
      ∀ z ∈ t, SubsolutionAt (u-v) l L B z := by
  obtain ⟨hJ,hω,hu,hv,hjj,ht,hA,hB,hsk,he⟩ := h
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hcomp := isCompact_closedBall x r
  obtain ⟨k,K,hk,hK,hb⟩ := localForm_bounds hcomp
    (fun _ hz ↦ hs.contDiffOn_iff.mp hJ (hrsub hz))
    (fun _ hz ↦ hω.continuousAt (hs.mem_nhds (hrsub hz)))
    (fun _ hz ↦ hs.contDiffOn_iff.mp hv (hrsub hz))
    (fun z hz ↦ hB z (hrsub hz))
  obtain ⟨D,hD⟩ := hcomp.bddAbove_image
    (((hJ.fderiv_of_isOpen (m := 0) hs (by simp)).continuousOn.norm).mono hrsub)
  refine ⟨ball x r, K⁻¹, ((2*n : ℝ)*k⁻¹), ((n : ℝ)*(D*(k⁻¹+k⁻¹))), isOpen_ball,
    mem_ball_self hr, (hu.sub hv).mono (ball_subset_closedBall.trans hrsub),
    inv_pos.mpr hK, ?_⟩
  intro z hz
  have hzc := ball_subset_closedBall hz
  have hzs := hrsub hzc
  have hc := hs.contDiffOn_iff.mp hu hzs
  have hc' := hs.contDiffOn_iff.mp hv hzs
  have hj := (hs.contDiffOn_iff.mp hJ hzs).differentiableAt_one
  refine density_subsolution hd (hc.sub hc') hj (hjj z hzs) _ _
    (localForm_skew (hsk z hzs)) (localForm_type (hjj z hzs) (ht z hzs)) (hA z hzs)
    (localForm_skew (hsk z hzs)) (localForm_type (hjj z hzs) (ht z hzs)) (hB z hzs)
    (he z hzs) ?_ hk hK (fun X ↦ (hb z hzc X).1) (fun X ↦ (hb z hzc X).2)
    (hD ⟨z,hzc,rfl⟩)
  intro X
  rw [localForm_apply, localForm_apply, complexHessian_sub hc hc' hj]
  ring

/-- On a compact connected manifold, admissible normalized potentials
with the same top power agree. Local equations are required only near
each chart centre. The elliptic inequality is not an assumption. -/
theorem normalized_unique_of_forms {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [ConnectedSpace M] (hd : finrank ℝ E = 2*n)
    {φ ψ : M → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hnφ : sSup (range φ) = 0) (hnψ : sSup (range ψ) = 0)
    (he : ∀ p : M, ∃ (s : Set E) (J : E → E →L[ℝ] E) (ω : E → Tensor E),
      IsOpen s ∧ chartAt E p p ∈ s ∧ s ⊆ (chartAt E p).target ∧
      EqualVolumeOn n s J ω (localPotential E φ p) (localPotential E ψ p)) :
    φ = ψ := by
  apply normalized_unique (E := E) hφ hψ hnφ hnψ
  intro p
  obtain ⟨s,J,ω,hs,hp,_,h⟩ := he p
  exact local_comparison hd hs h hp

end MAKH.Strong
