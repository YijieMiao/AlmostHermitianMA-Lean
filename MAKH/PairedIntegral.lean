module

public import MAKH.PairedWeight

@[expose] public section

/-!
# Differentiation of the actual averaged endpoint value

The parameter z has law dz/2 on [-1,1]. A local C² hypothesis along a
compact parameter rectangle suffices. Both differentiations under the
integral use uniform bounds obtained from continuity on that rectangle.
-/

noncomputable section

open Filter Topology Set MeasureTheory

namespace MAKH.Paired

open Profile

variable {a : ℝ}

private theorem slice {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc (-a) a ×ˢ segment))
    {t : ℝ} (ht : t ∈ Icc (-a) a) : ContinuousOn (fun z => f (t,z)) segment :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨ht,hz⟩)

theorem average_deriv {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-a) a ×ˢ segment))
    (hg : ContinuousOn g (Icc (-a) a ×ˢ segment))
    (hd : ∀ t ∈ Ioo (-a) a, ∀ z ∈ segment,
      HasDerivAt (fun u => f (u,z)) (g (t,z)) t)
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    HasDerivAt (fun u => ∫ z, f (u,z) ∂intervalLaw) (∫ z, g (t,z) ∂intervalLaw) t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hn := isOpen_Ioo.mem_nhds ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u z => f (u,z))
    (F' := fun u z => g (u,z)) hn ?_ (law_int (slice hf (Ioo_subset_Icc_self ht)))
    (law_int (slice hg (Ioo_subset_Icc_self ht))).aestronglyMeasurable ?_
    (integrable_const B) ?_).2
  · filter_upwards [hn] with u hu using
      (law_int (slice hf (Ioo_subset_Icc_self hu))).aestronglyMeasurable
  · exact ae_segment.mono fun z hz u hu => hB (u,z) ⟨Ioo_subset_Icc_self hu,hz⟩
  · exact ae_segment.mono fun z hz u hu => hd u hu z hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : ℝ → E} {F : E → ℝ}

/-- Affine variation in a fixed chart of the endpoint map. -/
def affinePath (u v : ℝ → E) (b : ℝ × ℝ) := u b.2 + b.1 • v b.2

theorem affinePath_deriv (u v : ℝ → E) (t z : ℝ) :
    HasDerivAt (fun s => affinePath u v (s,z)) (v z) t := by
  have d := ((hasDerivAt_id' t).smul_const (v z)).const_add (u z)
  rw [one_smul] at d
  exact d

/-- The averaged function of the single variation parameter. -/
def average (F : E → ℝ) (u v : ℝ → E) (t : ℝ) : ℝ :=
  ∫ z, F (affinePath u v (t,z)) ∂intervalLaw

private theorem affine_deriv_two (u v : ℝ → E) (s z : ℝ)
    (hh : ContDiffAt ℝ 2 F (affinePath u v (s,z))) :
    HasDerivAt (fun t => fderiv ℝ F (affinePath u v (t,z)) (v z))
      (fderiv ℝ (fderiv ℝ F) (affinePath u v (s,z)) (v z) (v z)) s := by
  have h := (hh.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have d : HasDerivAt (fun t => fderiv ℝ F (affinePath u v (t,z)))
      (fderiv ℝ (fderiv ℝ F) (affinePath u v (s,z)) (v z)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => affinePath u v (t,z))
      (l := fderiv ℝ F) s h.hasFDerivAt (affinePath_deriv u v s z)
  have d' := d.clm_apply (hasDerivAt_const s (v z))
  simp only [map_zero, add_zero] at d'
  exact d'

/-- Both derivatives, with the second expressed via the actual second
Fréchet differential rather than separately specified Hessian data. -/
theorem average_hessian (hu : ContinuousOn u segment) (hv : ContinuousOn v segment)
    (ha : 0 < a) (hc : ∀ b ∈ Icc (-a) a ×ˢ segment, ContDiffAt ℝ 2 F (affinePath u v b)) :
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (average F u v) t) ∧
    deriv (average F u v) 0 = ∫ z, fderiv ℝ F (u z) (v z) ∂intervalLaw ∧
    HasDerivAt (deriv (average F u v))
      (∫ z, fderiv ℝ (fderiv ℝ F) (u z) (v z) (v z) ∂intervalLaw) 0 := by
  let R := Icc (-a) a ×ˢ segment
  let Y := affinePath u v
  let Y' := fun b : ℝ × ℝ => v b.2
  let f := F ∘ Y
  let g := fun b => fderiv ℝ F (Y b) (Y' b)
  let k := fun b => fderiv ℝ (fderiv ℝ F) (Y b) (Y' b) (Y' b)
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have hv' : ContinuousOn Y' R := hv.comp continuousOn_snd (fun _ hb => hb.2)
  have hu' : ContinuousOn (fun b : ℝ × ℝ => u b.2) R :=
    hu.comp continuousOn_snd (fun _ hb => hb.2)
  have hY : ContinuousOn Y R := hu'.add (continuousOn_fst.smul hv')
  have hf : ContinuousOn f R :=
    fun b hb => (hc b hb).continuousAt.comp_continuousWithinAt (hY b hb)
  have hg' : ContinuousOn (fderiv ℝ F ∘ Y) R := fun b hb =>
    ((hc b hb).fderiv_right (m := 1) le_rfl).continuousAt.comp_continuousWithinAt (hY b hb)
  have hk' : ContinuousOn (fderiv ℝ (fderiv ℝ F) ∘ Y) R := fun b hb =>
    (((hc b hb).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
      (by simp)).continuousAt.comp_continuousWithinAt (hY b hb)
  have hg : ContinuousOn g R := hg'.clm_apply hv'
  have hk : ContinuousOn k R := (hk'.clm_apply hv').clm_apply hv'
  have h1 (t : ℝ) (ht : t ∈ Ioo (-a) a) :
      HasDerivAt (average F u v) (∫ z, g (t,z) ∂intervalLaw) t := by
    refine average_deriv hf hg ?_ ht
    intro s hs z hz
    have h := (hc (s,z) ⟨Ioo_subset_Icc_self hs,hz⟩).differentiableAt (by decide)
    exact h.hasFDerivAt.comp_hasDerivAt s (affinePath_deriv u v s z)
  have h2 : HasDerivAt (fun t => ∫ z, g (t,z) ∂intervalLaw)
      (∫ z, k (0,z) ∂intervalLaw) 0 := by
    refine average_deriv hg hk ?_ hz
    intro s hs z hz
    exact affine_deriv_two u v s z (hc (s,z) ⟨Ioo_subset_Icc_self hs,hz⟩)
  have heq : deriv (average F u v) =ᶠ[𝓝 0] fun t => ∫ z, g (t,z) ∂intervalLaw := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using (h1 t ht).deriv
  refine ⟨?_,?_,?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using (h1 t ht).differentiableAt
  · simpa only [g, Y, Y', affinePath, zero_smul, add_zero] using heq.eq_of_nhds
  · simpa only [k, Y, Y', affinePath, zero_smul, add_zero] using h2.congr_of_eventuallyEq heq

end MAKH.Paired
