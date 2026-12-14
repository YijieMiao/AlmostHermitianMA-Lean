module

public import MAKH.TwoPointSmall
public import MAKH.TwoPointWeight

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.TwoPoint

variable {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {η Ω : ℝ → ℝ} {K C B R : ℝ}

/-- Local geometric input to the two comparisons. The constants in both
the barrier and the comparison are fixed before the solution. -/
def LocalJets (i : ι) (K C R : ℝ) (φ f : X → ℝ) : Prop :=
  ∀ (S : ℝ), 0 < S → S ≤ R → ∀ (ψ : ℝ → ℝ),
    (∀ r ∈ Ioo 0 S, ContDiffAt ℝ 2 ψ r ∧ 0 < ψ r ∧ 0 ≤ P ψ r ∧ P ψ r ≤ 1) →
    Jets i φ (weight K φ) f ψ (P ψ) (Q ψ) K (strength K) (upper K C) S

def Data (i : ι) (K C B R : ℝ) (Ω η : ℝ → ℝ) (φ f : X → ℝ) : Prop :=
  Continuous φ ∧ (∀ x, -C ≤ φ x ∧ φ x ≤ 0) ∧
  (∀ x y, dist x y < R → Real.log (f x) - Real.log (f y) ≤ densityError Ω B (dist x y)) ∧
  (∀ x y, dist x y < R → φ y - φ x ≤ η (dist x y)) ∧ LocalJets i K C R φ f

/-- Common reduction, with the interval of the cost chosen before φ and f. -/
theorem round (i : ι) (hK : 0 ≤ K)
    {S d : ℝ} (hs : 0 < S) (hs' : S ≤ R) (hd : 0 < d)
    {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Icc 0 S)) (h0 : ψ 0 = 0)
    (hlo : ∀ r ∈ Icc 0 S, d*r ≤ ψ r)
    (hreg : ∀ r ∈ Ioo 0 S, ContDiffAt ℝ 2 ψ r ∧ 0 < ψ r ∧ 0 ≤ P ψ r ∧ P ψ r ≤ 1)
    (hsm : SmallScale (densityError Ω B) η (P ψ) (Q ψ) (Fintype.card ι) K (upper K C)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ f : X → ℝ), Data i K C B R Ω η φ f →
      ∀ x y, |φ x - φ y| ≤ L*ψ (min (dist x y) S) := by
  obtain ⟨L,hL,h⟩ := barrier (X:=X) (C:=C) i hK (strength_ge K) hs hd
    (Real.exp_pos (Φ K (-C))) hc h0 hlo hsm
  refine ⟨L,hL,?_⟩
  rintro φ f ⟨hφ,hb,hf,hm,hj⟩
  exact h φ (weight K φ) f hφ (weight_continuous hφ K) (weight_bounds hK hb)
    (fun x y => by linarith [(hb x).1,(hb y).2])
    (fun x y hxy => hf x y (hxy.trans_le hs'))
    (fun x y hxy => hm x y (hxy.trans_le hs')) (hj S hs hs' ψ hreg)

theorem holder (i : ι) (hK : 0 ≤ K) (hB : 0 ≤ B) (hR : 0 < R) (hR' : R ≤ 1)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hΩn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ Ω r) (hηn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ η r) (C : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ f : X → ℝ), Data i K C B R Ω η φ f →
      ∀ x y, |φ x - φ y| ≤ L*√(dist x y) := by
  have hs := sqrt_small (Fintype.card ι) K (upper_pos hK C).le hB hΩ hη hΩn hηn
  have hlo (r : ℝ) (hr : r ∈ Icc 0 R) : 1*r ≤ √r := by
    rw [one_mul,Real.le_sqrt hr.1 hr.1]
    nlinarith [hr.1,hr.2]
  have hreg (r : ℝ) (hr : r ∈ Ioo 0 R) :
      ContDiffAt ℝ 2 Real.sqrt r ∧ 0 < √r ∧ 0 ≤ P Real.sqrt r ∧ P Real.sqrt r ≤ 1 := by
    rw [(sqrt_pq hr.1).1]
    exact ⟨Real.contDiffAt_sqrt hr.1.ne',Real.sqrt_pos.mpr hr.1,by norm_num,by norm_num⟩
  obtain ⟨L,hL,h⟩ := round (X:=X) i hK hR le_rfl zero_lt_one
    Real.continuous_sqrt.continuousOn Real.sqrt_zero hlo hreg hs
  exact ⟨L,hL,fun φ f hφ x y => (h φ f hφ x y).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hL.le)⟩

theorem lipschitz (i : ι) (hK : 0 ≤ K) (hB : 0 ≤ B) (hR : 0 < R) (hR' : R ≤ 1)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hΩn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t) (hηn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ η r)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hi : DiniAt Ω R 1) (C : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ f : X → ℝ), Data i K C B R Ω η φ f →
      ∀ x y, |φ x - φ y| ≤ L*dist x y := by
  have hn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ Ω r := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hΩn r ⟨hr.1,hr.2.le⟩
  obtain ⟨H,hH,hh⟩ := holder (X:=X) i hK hB hR hR' hΩ hη hn hηn C
  obtain ⟨hm',hl,hi'⟩ := (scale_inputs hR hm hΩn).1 hi
  obtain ⟨θ,hθ,hθm,hθp,hθi,hθo,_⟩ := scale_lemma hR hm' hl hi'
  have hsm := dini_small (Fintype.card ι) hK (upper_pos hK C).le hB hH.le hΩ hn
    (half_pos hR) (hθ.differentiableOn (by simp)) hθm hθp hθi hθo
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsm
  let S := min δ (R/2)
  have hs : 0 < S := lt_min hδ (half_pos hR)
  have hs' : S ≤ R/2 := min_le_right _ _
  have hsi := hθi.mono_set (Ioc_subset_Ioc (le_refl 0) hs')
  obtain ⟨hc,h0,d,D,hd,hD,hbounds⟩ := gauge_bounds hs hsi
  have hreg (r : ℝ) (hr : r ∈ Ioo 0 S) :
      ContDiffAt ℝ 2 (gaugePsi θ 1) r ∧ 0 < gaugePsi θ 1 r ∧
        0 ≤ P (gaugePsi θ 1) r ∧ P (gaugePsi θ 1) r ≤ 1 := by
    obtain ⟨hp,hp',_⟩ := hgood ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
    exact ⟨((gauge_smooth hθ hsi).contDiffAt (Ioo_mem_nhds hr.1 hr.2)).of_le (by simp),
      gaugePsi_pos _ _ hr.1,(by norm_num : (0:ℝ) ≤ 1/3).trans hp,hp'⟩
  obtain ⟨L,hL,h⟩ := round (X:=X) i hK hs (hs'.trans (half_le_self hR.le)) hd
    hc h0 (fun r hr => (hbounds r hr).1) hreg hsm
  refine ⟨L*D,mul_pos hL hD,?_⟩
  intro φ f hφ x y
  have hu (u v : X) (_ : dist u v < R) : φ v - φ u ≤ normHalf H (dist u v) :=
    (le_abs_self _).trans (by simpa only [normHalf,dist_comm v u] using hh φ f hφ v u)
  refine (h φ f ⟨hφ.1,hφ.2.1,hφ.2.2.1,hu,hφ.2.2.2.2⟩ x y).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hbounds _ ⟨le_min dist_nonneg hs.le,min_le_right _ _⟩).2.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hD.le)) hL.le

end MAKH.TwoPoint

