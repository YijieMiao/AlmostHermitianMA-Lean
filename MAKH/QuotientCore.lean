module
public import MAKH.TwoPointWeight
public import MAKH.MaxBasePaper
public import MAKH.GeoPathContact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real ContDiff
namespace MAKH.TwoPoint

variable {X : Type*} [MetricSpace X] {φ W : X → ℝ} {ψ : ℝ → ℝ} {x y : X} {L S : ℝ}

def quotient (φ W : X → ℝ) (ψ : ℝ → ℝ) (x y : X) : ℝ :=
  (φ y - φ x) / (W x * ψ (dist x y))

def quotients (φ W : X → ℝ) (ψ : ℝ → ℝ) : Set ℝ :=
  {l | ∃ x y, x ≠ y ∧ quotient φ W ψ x y = l}

def optimalSlope (φ W : X → ℝ) (ψ : ℝ → ℝ) := sSup (quotients φ W ψ)

def cutoff (ψ : ℝ → ℝ) (S r : ℝ) := ψ (min r S)

theorem slope_bound_iff (hw : ∀ t, 0 < W t) (hs : 0 < S) (h₀ : ψ 0 = 0)
    (hψ : ∀ r ∈ Ioc 0 S, 0 < ψ r) :
    L ∈ upperBounds (quotients φ W (cutoff ψ S)) ↔
      ∀ z, score φ W ψ L S z ≤ 0 := by
  constructor
  · rintro h ⟨a,b⟩
    by_cases hab : a = b
    · simp [score,hab,min_eq_left hs.le,h₀]
    have hq : quotient φ W (cutoff ψ S) a b ≤ L := h ⟨a,b,hab,rfl⟩
    have hp := hψ _ ⟨lt_min (dist_pos.mpr hab) hs,min_le_right _ _⟩
    exact sub_nonpos.mpr (by rw [mul_assoc];exact (div_le_iff₀ (mul_pos (hw a) hp)).mp hq)
  · rintro h _ ⟨a,b,hab,rfl⟩
    have hp := hψ _ ⟨lt_min (dist_pos.mpr hab) hs,min_le_right _ _⟩
    exact (div_le_iff₀ (mul_pos (hw a) hp)).mpr
      (by rw [← mul_assoc];exact sub_nonpos.mp (h (a,b)))

theorem contact_iff (hw : ∀ t, 0 < W t) (hs : 0 < S) (h₀ : ψ 0 = 0)
    (hψ : ∀ r ∈ Ioc 0 S, 0 < ψ r) (hxy : x ≠ y) :
    IsGreatest (quotients φ W (cutoff ψ S)) L ∧ quotient φ W (cutoff ψ S) x y = L ↔
      IsMaxOn (score φ W ψ L S) univ (x,y) ∧ score φ W ψ L S (x,y) = 0 := by
  have hp := hψ _ ⟨lt_min (dist_pos.mpr hxy) hs,min_le_right _ _⟩
  have he : quotient φ W (cutoff ψ S) x y = L ↔ score φ W ψ L S (x,y) = 0 := by
    unfold quotient score cutoff
    rw [sub_eq_zero,div_eq_iff (mul_pos (hw x) hp).ne',mul_assoc]
  constructor
  · rintro ⟨hg,hq⟩
    refine ⟨?_,he.mp hq⟩
    intro z _
    rw [he.mp hq]
    exact (slope_bound_iff hw hs h₀ hψ).mp hg.2 z
  · rintro ⟨hm,hz⟩
    have hq := he.mpr hz
    refine ⟨⟨⟨x,y,hxy,hq⟩,(slope_bound_iff hw hs h₀ hψ).mpr ?_⟩,hq⟩
    intro z
    exact (hm (mem_univ z)).trans_eq hz

/-- Local contact for any extension of the cost. Only its values near
the actual (positive) separation matter. -/
theorem quotient_contact {Ψ : ℝ → ℝ} (hw : ∀ t, 0 < W t)
    (hΨ : ∀ r, 0 < r → 0 < Ψ r) (he : ∀ r ∈ Ioo 0 S, Ψ r = ψ r)
    (hd : dist x y ∈ Ioo 0 S) (hm : IsGreatest (quotients φ W Ψ) L)
    (hxy : quotient φ W Ψ x y = L) :
    φ y - φ x = L * W x * ψ (dist x y) ∧
      score φ W ψ L S (x,y) = 0 ∧ IsLocalMax (score φ W ψ L S) (x,y) := by
  have hv := (div_eq_iff (mul_pos (hw x) (hΨ _ hd.1)).ne').mp hxy
  rw [he _ hd,← mul_assoc] at hv
  have hz : score φ W ψ L S (x,y) = 0 := by
    simp only [score,min_eq_left hd.2.le,hv,sub_self]
  refine ⟨hv,hz,?_⟩
  have hc : Continuous (fun z : X × X => dist z.1 z.2) := continuous_fst.dist continuous_snd
  filter_upwards [hc.continuousAt (x:=(x,y)) (Ioo_mem_nhds hd.1 hd.2)] with z hz'
  change dist z.1 z.2 ∈ Ioo 0 S at hz'
  have hq : quotient φ W Ψ z.1 z.2 ≤ L := hm.2 ⟨_,_,dist_pos.mp hz'.1,rfl⟩
  have hl := (div_le_iff₀ (mul_pos (hw _) (hΨ _ hz'.1))).mp hq
  rw [he _ hz',← mul_assoc] at hl
  rw [hz,score,min_eq_left hz'.2.le]
  exact sub_nonpos.mpr hl

/-- The limsup bound is only along positive separations. A single
strict test is enough for compactness away from the diagonal. -/
theorem off_diagonal [CompactSpace X] (hφ : Continuous φ) (hW : Continuous W)
    (hw : ∀ t, 0 < W t) (hψ : ContinuousOn ψ (Ioi 0)) (hp : ∀ r, 0 < r → 0 < ψ r)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, C < t → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b, dist a b = r →
      quotient φ W ψ a b ≤ t)
    (ht : ∃ a b, a ≠ b ∧ C < quotient φ W ψ a b) :
    let L := optimalSlope φ W ψ
    0 < L ∧ C < L ∧ IsGreatest (quotients φ W ψ) L ∧
      ∃ x y, x ≠ y ∧ quotient φ W ψ x y = L := by
  intro L
  obtain ⟨a,b,hab,ht'⟩ := ht
  obtain ⟨t,hCt,hta⟩ := exists_between ht'
  obtain ⟨δ,hδ,hlo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd _ hCt)
  let K := {z : X × X | δ ≤ dist z.1 z.2}
  have hk : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have hmem : (a,b) ∈ K :=
    le_of_not_gt (fun h => hta.not_ge (hlo ⟨dist_pos.mpr hab,h⟩ a b rfl))
  have hc : ContinuousOn (fun z : X × X => quotient φ W ψ z.1 z.2) K :=
    ((hφ.comp continuous_snd).sub (hφ.comp continuous_fst)).continuousOn.div
      ((hW.comp continuous_fst).continuousOn.mul
        (hψ.comp (continuous_fst.dist continuous_snd).continuousOn
          (fun _ hz => hδ.trans_le hz)))
      (fun z hz => (mul_pos (hw _) (hp _ (hδ.trans_le hz))).ne')
  obtain ⟨⟨x,y⟩,hx,hmax⟩ := hk.exists_isMaxOn ⟨_,hmem⟩ hc
  have hxy : x ≠ y := dist_pos.mp (hδ.trans_le hx)
  have hx' : C < quotient φ W ψ x y := ht'.trans_le (hmax hmem)
  have hg : IsGreatest (quotients φ W ψ) (quotient φ W ψ x y) := by
    refine ⟨⟨x,y,hxy,rfl⟩,?_⟩
    rintro _ ⟨u,v,huv,rfl⟩
    rcases lt_or_ge (dist u v) δ with h|h
    · exact (hlo ⟨dist_pos.mpr huv,h⟩ u v rfl).trans (hta.le.trans (hmax hmem))
    · exact hmax (show (u,v) ∈ K from h)
  have hL : L = quotient φ W ψ x y := hg.csSup_eq
  rw [hL]
  exact ⟨hC.trans_lt hx',hx',hg,x,y,hxy,rfl⟩

end MAKH.TwoPoint
