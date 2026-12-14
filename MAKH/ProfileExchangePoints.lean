module

public import MAKH.ProfileLebesgue
public import MAKH.ProfileLaw
public import MAKH.ProfileEuler
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section
noncomputable section
open Metric Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℝ → E} {x y q B ρ K : ℝ} {a : E} {G : E → E}

/-- Precise values of a representative on the open profile interval. -/
def ProfilePoint (h : ℝ → E) (z : ℝ) : Prop :=
  z ∈ Ioo (-1 : ℝ) 1 ∧
    Tendsto (fun r ↦ ⨍ t in closedBall z r, ‖h t - h z‖) (𝓝[>] 0) (𝓝 0)

omit [InnerProductSpace ℝ E] in
/-- Any continuous closed scalar inequality on the graph of a profile
extends from almost every parameter to every interior Lebesgue point. -/
theorem point_nonneg (hh : Integrable h intervalLaw) (hx : ProfilePoint h x)
    {f : ℝ × E → ℝ} (hf : Continuous f) (hpos : ∀ᵐ t ∂intervalLaw, 0 ≤ f (t,h t)) :
    0 ≤ f (x,h x) := by
  by_contra! hneg
  obtain ⟨δ,hδ,hf'⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hf continuous_const).mem_nhds hneg)
  obtain ⟨r₀,hr₀,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Icc_mem_nhds hx.1.1 hx.1.2)
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < r ∧ r < δ ∧ r < r₀ ∧ (⨍ t in closedBall x r, ‖h t - h x‖) < δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr₀),hx.2.eventually (gt_mem_nhds hδ)]
      with r hr hr' hr'' havg
    exact ⟨hr,hr',hr'',havg⟩
  obtain ⟨r,hr,hsmall,hr',havg⟩ := ht.exists
  have hsb : closedBall x r ⊆ Icc (-1:ℝ) 1 :=
    (closedBall_subset_closedBall (le_of_lt hr')).trans hsub
  rw [intervalLaw,ae_ennreal_smul_measure_iff (by norm_num)] at hpos
  rw [intervalLaw,integrable_smul_measure (by norm_num) (by norm_num)] at hh
  have hfin : volume (closedBall x r) ≠ ⊤ := (isCompact_closedBall x r).measure_lt_top.ne
  have hi : IntegrableOn (fun t ↦ ‖h t - h x‖) (closedBall x r) :=
    (IntegrableOn.mono_set (show IntegrableOn h (Icc (-1:ℝ) 1) volume from hh) hsb
      |>.sub (integrableOn_const (C:=h x) hfin)).norm
  have hμ := measure_le_setAverage_pos (measure_closedBall_pos volume x hr).ne'
    hfin hi
  apply hμ.ne'
  apply measure_mono_null (t:= {t | ¬ (t ∈ Icc (-1:ℝ) 1 → 0 ≤ f (t,h t))}) _
    (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hpos))
  rintro t ⟨ht,ht'⟩ hp
  apply (hp (hsb ht)).not_gt
  apply hf'
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_eq_norm (h t)]
  exact ⟨(mem_closedBall.mp ht).trans_lt hsmall,ht'.trans_lt havg⟩

variable [CompleteSpace E]

/-- The sign and the quantitative estimate at each pair of Lebesgue
points, before replacing the measurable maximizer by a smooth version. -/
theorem exchange_points (hq : 0 < q) (hB : 0 ≤ B) (hgap : 2 * K ≤ q * (1+B))
    (hc : Continuous G)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : Integrable h intervalLaw) (hb : ∀ᵐ t ∂intervalLaw, ‖h t‖ ≤ ρ)
    (hR : Integrable (fun t => residual G q B a t (h t)) intervalLaw)
    (hv : Stationary intervalLaw ρ h (fun t => residual G q B a t (h t)))
    (hx : ProfilePoint h x) (hy : ProfilePoint h y) :
    0 ≤ ⟪residual G q B a x (h x) - residual G q B a y (h y), h x - h y⟫ ∧
    ‖h x - h y‖ ≤ 2 * B / (1+B) * ‖a‖ * |x-y| := by
  let R := fun s : ℝ × E ↦ residual G q B a s.1 s.2
  have hrc : Continuous R := by unfold R residual; fun_prop
  have hsign := ae_ae_of_ae_prod (exchange_sign hh hR hb hv)
  have hs : 0 ≤ ⟪R (x,h x) - R (y,h y),h x - h y⟫ := by
    apply point_nonneg hh hx (f:=fun s ↦ ⟪R s - R (y,h y), s.2 - h y⟫) (by fun_prop)
    filter_upwards [hsign] with t ht
    exact point_nonneg hh hy (f:=fun s ↦ ⟪R (t,h t) - R s,h t - s.2⟫) (by fun_prop) ht
  have hbd (t) (ht : ProfilePoint h t) : ‖h t‖ ≤ ρ :=
    sub_nonneg.mp (point_nonneg hh ht (f:=fun s ↦ ρ - ‖s.2‖) (by fun_prop)
      (hb.mono fun _ h' ↦ sub_nonneg.mpr h'))
  exact ⟨hs,gap_estimate hq hB hgap (hg _ _ (hbd x hx) (hbd y hy)) hs⟩

end MAKH.Profile
