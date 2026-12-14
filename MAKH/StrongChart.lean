module

public import MAKH.Strong
public import MAKH.Comparison

@[expose] public section

namespace MAKH.Strong

open Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {ι : Type*} [Fintype ι] {u : E → ℝ} {z : E} {l L B : ℝ}

/-- Construction of the principal part from a finite list of directions.
The list may vary with the base point and need not itself be a basis. -/
theorem SubsolutionAt.of_directions (e : ι → E) (b : E)
    (hl : ∀ v : E, l * ‖v‖ ^ 2 ≤ ∑ i, ⟪v,e i⟫^2)
    (hL : ∑ i, ‖e i‖ ^ 2 ≤ L) (hb : ‖b‖ ≤ B)
    (hop : 0 ≤ (∑ i, fderiv ℝ (fderiv ℝ u) z (e i) (e i)) + fderiv ℝ u z b) :
    SubsolutionAt u l L B z := by
  let A : Tensor E →ₗ[ℝ] ℝ := {
    toFun := fun H ↦ ∑ i, H (e i) (e i)
    map_add' := by intro H K; simp only [add_apply, Finset.sum_add_distrib]
    map_smul' := by intro a H; simp only [smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply] }
  refine ⟨A, b, fun H h ↦ Finset.sum_nonpos fun i _ ↦ h (e i), ?_, ?_, hb, hop⟩
  · intro v
    change _ ≤ ∑ i, radial v (e i) (e i)
    simpa [radial, sq] using hl v
  · change ∑ i, ⟪e i,e i⟫ ≤ _
    simpa only [real_inner_self_eq_norm_sq] using hL

/-- The real Laplacian in any orthonormal basis has unit ellipticity. -/
theorem SubsolutionAt.of_laplacian (e : OrthonormalBasis ι ℝ E)
    (hop : 0 ≤ ∑ i, fderiv ℝ (fderiv ℝ u) z (e i) (e i)) :
    SubsolutionAt u 1 (Fintype.card ι) 0 z := by
  apply SubsolutionAt.of_directions e 0
  · intro v
    simpa only [one_mul, Real.norm_eq_abs, sq_abs] using
      (e.sum_sq_norm_inner_left v).ge
  · simp [e.norm_eq_one]
  · simp
  · simpa only [map_zero, add_zero] using hop

variable [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]

/-- Strong maximum principle on a connected manifold. The subsolution
inequality and all coefficient bounds are required only on a neighbourhood
of each chart centre. No uniform choice over the atlas is needed. -/
theorem maximum_manifold {f : M → ℝ} (hf : Continuous f)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContDiffOn ℝ 2 (localPotential E f p) s ∧ 0 < l ∧
      ∀ z ∈ s, SubsolutionAt (localPotential E f p) l L B z)
    {x : M} (hx : ∀ y, f y ≤ f x) :
    ∀ y, f y = f x := by
  let U := {y | f y = f x}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change f p = f x at hp
    obtain ⟨s, l, L, B, hs, hps, hsm, hl, hop⟩ := hc p
    have hcen : localPotential E f p (chartAt E p p) = f x := by
      rw [localPotential, Function.comp_apply, (chartAt E p).left_inv (mem_chart_source E p), hp]
    have hm : ∀ z ∈ s, localPotential E f p z ≤ localPotential E f p (chartAt E p p) :=
      fun z _ ↦ (hx ((chartAt E p).symm z)).trans_eq hcen.symm
    have hn := maximum_neighborhood hs hsm hl hop hps hm
    have ht := ((chartAt E p).continuousAt (mem_chart_source E p)).tendsto
    filter_upwards [ht.eventually hn, (chartAt E p).open_source.mem_nhds (mem_chart_source E p)]
      with q hq hsrc
    have he := hq.2.trans hcen
    rwa [localPotential, Function.comp_apply, (chartAt E p).left_inv hsrc] at he
  have hcl : IsClopen U := ⟨isClosed_eq hf continuous_const, ho⟩
  have hall := hcl.eq_univ ⟨x,rfl⟩
  exact fun y ↦ show y ∈ U from hall.symm ▸ mem_univ y

/-- The final normalization step for uniqueness of potentials in MA §4.2.
Here the differential hypothesis is only an inequality for the difference. -/
theorem normalized_unique [CompactSpace M] [Nonempty M]
    {φ v : M → ℝ} (hφ : Continuous φ) (hv : Continuous v)
    (hnφ : sSup (range φ) = 0) (hnv : sSup (range v) = 0)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContDiffOn ℝ 2 (localPotential E (φ-v) p) s ∧ 0 < l ∧
      ∀ z ∈ s, SubsolutionAt (localPotential E (φ-v) p) l L B z) :
    φ = v := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  have hm : IsGreatest (range v) (v x) :=
    ⟨mem_range_self _, by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hφ.sub hv).continuousOn
  have he : ∀ y, φ y - v y = φ p - v p :=
    maximum_manifold (hφ.sub hv) hc (x := p) (fun y ↦ hp (mem_univ y))
  have hm' : IsGreatest (range φ) (φ x) := by
    refine ⟨mem_range_self _, ?_⟩
    rintro _ ⟨y,rfl⟩
    have hy : v y ≤ v x := hx (mem_univ y)
    linarith only [he x, he y, hy]
  funext y
  linarith only [he x, he y, hm.csSup_eq.symm.trans hnv, hm'.csSup_eq.symm.trans hnφ]

end MAKH.Strong
