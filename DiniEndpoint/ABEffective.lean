module

public import MAKH.Modulus
public import TauCeti.Geometry.Manifold.Riemannian.Distance

@[expose] public section

/-!
# The effective modulus of nondecreasing data

The infimum is over every positive smaller scale. Neither continuity away
from zero nor concavity is required. On a compact Riemannian manifold the
subdivision bound below follows from the length characterization of distance.
-/

open Filter Set Topology MeasureTheory Bundle Manifold
open scoped Manifold

noncomputable section

namespace MAKH.ABEffective

variable {Ω : ℝ → ℝ} {R r s t d : ℝ}

/-- The largest minorant with nonincreasing quotient by the radius. -/
def eff (Ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * sInf ((fun s => Ω s / s) '' Ioc 0 r)

@[simp] theorem eff_zero (Ω : ℝ → ℝ) : eff Ω 0 = 0 := by simp [eff]

private theorem below (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hr : r ≤ R) :
    BddBelow ((fun s => Ω s / s) '' Ioc 0 r) := by
  refine ⟨0, ?_⟩
  rintro b ⟨s,hs,rfl⟩
  exact div_nonneg (hn s ⟨hs.1.le, hs.2.trans hr⟩) hs.1.le

theorem eff_nonneg (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hr : r ∈ Icc 0 R) :
    0 ≤ eff Ω r := by
  rcases hr.1.eq_or_lt with h|h
  · simp [← h]
  refine mul_nonneg hr.1 (le_csInf ((nonempty_Ioc.mpr h).image _) ?_)
  rintro b ⟨s,hs,rfl⟩
  exact div_nonneg (hn s ⟨hs.1.le, hs.2.trans hr.2⟩) hs.1.le

theorem eff_le_scale (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t)
    (hr : r ∈ Ioc 0 R) (hs : s ∈ Ioc 0 r) : eff Ω r ≤ r * (Ω s / s) :=
  mul_le_mul_of_nonneg_left (csInf_le (below hn hr.2) (mem_image_of_mem _ hs)) hr.1.le

theorem eff_le (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hr : r ∈ Icc 0 R) :
    eff Ω r ≤ Ω r := by
  rcases hr.1.eq_or_lt with h|h
  · rw [← h,eff_zero]
    exact hn _ ⟨le_rfl,h.le.trans hr.2⟩
  exact (eff_le_scale hn ⟨h,hr.2⟩ ⟨h,le_rfl⟩).trans_eq (mul_div_cancel₀ _ h.ne')

private theorem le_eff (hr : 0 < r) {a : ℝ}
    (h : ∀ s ∈ Ioc 0 r, a ≤ r * (Ω s / s)) : a ≤ eff Ω r := by
  rw [eff,mul_comm,← div_le_iff₀ hr]
  refine le_csInf ((nonempty_Ioc.mpr hr).image _) ?_
  rintro b ⟨s,hs,rfl⟩
  exact (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact h s hs)

theorem eff_ratio_anti (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) :
    AntitoneOn (fun t => eff Ω t / t) (Ioc 0 R) := by
  intro r hr t ht hrt
  dsimp [eff]
  rw [mul_div_cancel_left₀ _ ht.1.ne',mul_div_cancel_left₀ _ hr.1.ne']
  exact csInf_le_csInf (below hn ht.2) ((nonempty_Ioc.mpr hr.1).image _)
    (image_mono (Ioc_subset_Ioc_right hrt))

theorem eff_mono (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hm : MonotoneOn Ω (Icc 0 R)) :
    MonotoneOn (eff Ω) (Icc 0 R) := by
  intro r hr t ht hrt
  rcases hr.1.eq_or_lt with h|h
  · rw [← h,eff_zero]
    exact eff_nonneg hn ht
  apply le_eff (h.trans_le hrt)
  intro s hs
  have hs' : s ∈ Icc 0 R := ⟨hs.1.le,hs.2.trans ht.2⟩
  have hq := div_nonneg (hn s hs') hs.1.le
  rcases le_total s r with hsr|hrs
  · exact (eff_le_scale hn ⟨h,hr.2⟩ ⟨hs.1,hsr⟩).trans (mul_le_mul_of_nonneg_right hrt hq)
  calc
    eff Ω r ≤ Ω r := eff_le hn hr
    _ ≤ Ω s := hm hr hs' hrs
    _ = s * (Ω s / s) := (mul_div_cancel₀ _ hs.1.ne').symm
    _ ≤ t * (Ω s / s) := mul_le_mul_of_nonneg_right hs.2 hq

theorem eff_scale_min (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hm : MonotoneOn Ω (Icc 0 R))
    (hr : r ∈ Ioc 0 R) (hd : d ∈ Icc 0 R) :
    eff Ω r * min 1 (d / r) ≤ eff Ω d := by
  rcases hd.1.eq_or_lt with h|h
  · simp [← h]
  rcases le_total d r with hdr|hrd
  · rw [min_eq_right ((div_le_one hr.1).mpr hdr)]
    calc
      eff Ω r * (d / r) = eff Ω r / r * d := by ring
      _ ≤ eff Ω d / d * d := mul_le_mul_of_nonneg_right
        (eff_ratio_anti hn ⟨h,hd.2⟩ hr hdr) h.le
      _ = eff Ω d := div_mul_cancel₀ _ h.ne'
  rw [min_eq_left ((one_le_div hr.1).mpr hrd),mul_one]
  exact eff_mono hn hm (Ioc_subset_Icc_self hr) hd hrd

theorem increment (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hm : MonotoneOn Ω (Icc 0 R))
    (hr : r ∈ Ioc 0 R) (hd : d ∈ Icc 0 R) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * eff Ω r * min 1 (d / r) ≤ ε * Ω d := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((eff_scale_min hn hm hr hd).trans (eff_le hn hd)) hε

theorem eff_eq_of_concave (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t)
    (hm : MonotoneOn Ω (Icc 0 R)) (hc : ConcaveOn ℝ (Icc 0 R) Ω)
    (hz : Ω 0 = 0) (hr : r ∈ Icc 0 R) : eff Ω r = Ω r := by
  refine le_antisymm (eff_le hn hr) ?_
  rcases hr.1.eq_or_lt with h|h
  · simp [← h,hz]
  apply le_eff h
  intro s hs
  have ha := concave_scale_min hm hc hz ⟨h,hr.2⟩ ⟨hs.1.le,hs.2.trans hr.2⟩
  rw [min_eq_right ((div_le_one h).mpr hs.2),← mul_div_assoc,div_le_iff₀ h] at ha
  rw [← mul_div_assoc,le_div_iff₀ hs.1,mul_comm r]
  exact ha

theorem eff_tendsto_zero (hR : 0 < R) (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t)
    (hlim : Tendsto Ω (𝓝[>] 0) (𝓝 0)) : Tendsto (eff Ω) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Icc 0 R :=
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hR)).mono fun _ h => Ioc_subset_Icc_self h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (he.mono fun _ h => eff_nonneg hn h) (he.mono fun _ h => eff_le hn h)

theorem eff_subadd (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hm : MonotoneOn Ω (Icc 0 R))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ R) :
    eff Ω (s+t) ≤ eff Ω s + eff Ω t := by
  rcases (add_nonneg hs ht).eq_or_lt with h|h
  · rw [← h,eff_zero]
    exact add_nonneg (eff_nonneg hn ⟨hs,by linarith⟩) (eff_nonneg hn ⟨ht,by linarith⟩)
  have ha := eff_scale_min hn hm ⟨h,hst⟩ ⟨hs,by linarith⟩
  have hb := eff_scale_min hn hm ⟨h,hst⟩ ⟨ht,by linarith⟩
  rw [min_eq_right ((div_le_one h).mpr (by linarith))] at ha hb
  have hc := add_le_add ha hb
  rwa [← mul_add,← add_div,div_self h.ne',mul_one] at hc

theorem eff_change (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hm : MonotoneOn Ω (Icc 0 R))
    (hs : s ∈ Icc 0 R) (ht : t ∈ Icc 0 R) : |eff Ω s - eff Ω t| ≤ eff Ω |s-t| := by
  wlog h : t ≤ s generalizing t s
  · rw [abs_sub_comm,abs_sub_comm s]
    exact this ht hs (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (eff_mono hn hm ht hs h)),
    abs_of_nonneg (sub_nonneg.mpr h),sub_le_iff_le_add]
  simpa using eff_subadd hn hm (sub_nonneg.mpr h) ht.1 (by simpa using hs.2)

theorem quarter_annulus (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hm : MonotoneOn Ω (Icc 0 R))
    (hr : r ∈ Ioc 0 R) :
    (∫ t in Ioc (r/4) r, eff Ω t / t) ≤ Real.log 4 * eff Ω r := by
  have hp := hr.1
  have ha := (dini_annulus (a := r/4) (by positivity) (by linarith) hr.2
    ((eff_mono hn hm).mono Ioc_subset_Icc_self)).2
  rwa [show r/(r/4) = 4 by field_simp,mul_comm] at ha

section Subdivision

variable {M : Type*} [MetricSpace M] {F : M → ℝ}

/-- Splitting distances into two prescribed lengths, without a chosen geodesic. -/
def CanSplit (M : Type*) [MetricSpace M] : Prop :=
  ∀ (x y : M) (s t : ℝ), 0 ≤ s → 0 ≤ t → dist x y ≤ s+t →
    ∃ z : M, dist x z ≤ s ∧ dist z y ≤ t

theorem subdivide (h : CanSplit M) (hF : IsDataModulus F Ω R)
    (hs : s ∈ Ioc 0 R) (N : ℕ) (x y : M) (hxy : dist x y ≤ N*s) :
    |F x - F y| ≤ N * Ω s := by
  obtain ⟨_,_,_,hm,_,_,hf⟩ := hF
  induction N generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hxy ⊢
    have he : x = y := dist_le_zero.mp hxy
    simp [he]
  | succ N ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm] at hxy ⊢
    obtain ⟨z,hxz,hzy⟩ := h x y s (N*s) hs.1.le
      (mul_nonneg (Nat.cast_nonneg _) hs.1.le) hxy
    have hle : dist x z ≤ R := hxz.trans hs.2
    have hstep := (hf x z hle).trans (hm ⟨dist_nonneg,hle⟩ (Ioc_subset_Icc_self hs) hxz)
    exact (abs_sub_le (F x) (F z) (F y)).trans (add_le_add hstep (ih z hzy))

theorem subdivide_ceil (h : CanSplit M) (hF : IsDataModulus F Ω R)
    (x y : M) (hxy : dist x y ≤ R) (hs : s ∈ Ioc 0 (dist x y)) :
    |F x - F y| ≤ (⌈dist x y / s⌉₊:ℝ) * Ω s ∧
      (⌈dist x y / s⌉₊:ℝ) * Ω s ≤ 2 * dist x y * (Ω s / s) := by
  have hs' : s ∈ Ioc 0 R := ⟨hs.1,hs.2.trans hxy⟩
  have hl := (div_le_iff₀ hs.1).mp (Nat.le_ceil (dist x y / s))
  refine ⟨subdivide h hF hs' _ x y hl, ?_⟩
  have hq : 1 ≤ dist x y / s := (one_le_div hs.1).mpr hs.2
  have hc := Nat.ceil_lt_add_one (zero_le_one.trans hq)
  calc
    (⌈dist x y / s⌉₊:ℝ) * Ω s ≤ (2 * (dist x y / s)) * Ω s :=
      mul_le_mul_of_nonneg_right (by linarith) (hF.2.2.1 s (Ioc_subset_Icc_self hs'))
    _ = 2 * dist x y * (Ω s / s) := by ring

theorem dist_bound (h : CanSplit M) (hF : IsDataModulus F Ω R)
    (x y : M) (hxy : dist x y ≤ R) : |F x - F y| ≤ 2 * eff Ω (dist x y) := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he|hp
  · have hxy' : x = y := dist_eq_zero.mp he.symm
    simp [hxy']
  rw [mul_comm 2,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_eff hp
  intro s hs
  obtain ⟨ha,hb⟩ := subdivide_ceil h hF x y hxy hs
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (ha.trans hb).trans_eq (by ring)

theorem data_reduction (h : CanSplit M) (hF : IsDataModulus F Ω R) :
    IsDataModulus F (fun r => 2 * eff Ω r) R := by
  have hb := dist_bound h hF
  obtain ⟨hR,hR',hn,hm,_,ht,_⟩ := hF
  refine ⟨hR,hR',fun _ hr => mul_nonneg (by norm_num) (eff_nonneg hn hr),
    fun _ hr _ hs hrs => mul_le_mul_of_nonneg_left (eff_mono hn hm hr hs hrs)
      (by norm_num),by simp,?_,hb⟩
  simpa using (eff_tendsto_zero hR hn ht).const_mul 2

theorem dini_reduction (h : CanSplit M) (hF : IsDataModulus F Ω R)
    (hd : DiniAt (eff Ω) R 1) :
    IsDataModulus F (fun r => 2 * eff Ω r) R ∧ DiniAt (fun r => 2 * eff Ω r) R 1 := by
  refine ⟨data_reduction h hF,dini_one.mpr ?_⟩
  refine IntegrableOn.congr_fun ((dini_one.mp hd).const_mul 2) ?_ measurableSet_Ioc
  intro r _
  simp [mul_div_assoc]

end Subdivision

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- Distance subdivision directly from near-minimizing paths. Compactness
attains the least distance to the second endpoint on the first closed ball. -/
theorem riemannian_split : CanSplit M := by
  intro x y s t hs ht hxy
  by_cases hnear : dist x y ≤ s
  · exact ⟨y,hnear,by simpa using ht⟩
  obtain ⟨z,hz,hmin⟩ := Metric.isClosed_closedBall.isCompact.exists_isMinOn
    (show (Metric.closedBall x s).Nonempty from ⟨x,Metric.mem_closedBall_self hs⟩)
    (show ContinuousOn (fun z : M => dist z y) _ from
      (continuous_id.dist continuous_const).continuousOn)
  refine ⟨z,by rwa [dist_comm],?_⟩
  by_contra! hz'
  obtain ⟨γ,h0,h1,hγ,hlen⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I
      (hxy.trans_lt (add_lt_add_right hz' s))
  have hcont : ContinuousOn (fun u => dist x (γ u)) (Icc 0 1) :=
    (show Continuous (fun z : M => dist x z) from
      continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc zero_le_one hcont
    (show s ∈ Icc (dist x (γ 0)) (dist x (γ 1)) from
      ⟨by simpa [h0] using hs,by simpa [h1] using (lt_of_not_ge hnear).le⟩)
  have hmem : γ u ∈ Metric.closedBall x s := by
    rw [Metric.mem_closedBall,dist_comm]
    exact hu'.le
  have hleast : dist z y ≤ dist (γ u) y := hmin hmem
  have ha := TauCeti.IsRiemannianManifold.edist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl hu.2)) hu.1
  have hb := TauCeti.IsRiemannianManifold.edist_le_pathELength
    (hγ.mono (Icc_subset_Icc hu.1 le_rfl)) hu.2
  change dist x (γ u) = s at hu'
  rw [h0,edist_dist,hu'] at ha
  rw [h1,edist_dist] at hb
  apply hlen.not_ge
  rw [ENNReal.ofReal_add hs dist_nonneg,← pathELength_add hu.1 hu.2]
  exact add_le_add ha ((ENNReal.ofReal_le_ofReal hleast).trans hb)

include I in
theorem riemannian_midpoint (x y : M) :
    ∃ z : M, dist x z ≤ dist x y / 2 ∧ dist z y ≤ dist x y / 2 :=
  riemannian_split I x y _ _ (by positivity) (by positivity) (by linarith)

include I in
theorem riemannian_reduction {F : M → ℝ} (hF : IsDataModulus F Ω R)
    (hd : DiniAt (eff Ω) R 1) :
    IsDataModulus F (fun r => 2 * eff Ω r) R ∧ DiniAt (fun r => 2 * eff Ω r) R 1 :=
  dini_reduction (riemannian_split I) hF hd

end Riemannian


end MAKH.ABEffective
