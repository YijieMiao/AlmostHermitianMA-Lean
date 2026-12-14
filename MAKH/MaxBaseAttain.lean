module

public import MAKH.MaxBaseCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace
namespace MAKH.Profile
variable {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : X → E → ℝ} {A : ℝ → ℝ} {ρ B K C L : ℝ}

set_option maxHeartbeats 1000000 in
/-- A global maximum over all centers and all measurable profiles.
The pointwise comparison at zero cost is included in the conclusion. -/
theorem attain_on_base (hρ : 0 < ρ) (hB : 0 ≤ B) (hK : 0 < K) (hL : 0 ≤ L)
    (hgap : C < K/2 * (1+B))
    (hU : ∀ x, Continuous (U x))
    (hjU : ContinuousOn (fun z : X × E => U z.1 z.2) (univ ×ˢ closedBall 0 ρ))
    (hl : ∀ x u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖U x u - U x v‖ ≤ L * ‖u-v‖)
    (hf : ∀ x u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      (U x u + U x v) / 2 ≤ U x (midpoint ℝ u v) + C * ‖u-v‖ ^ 2 / 8)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * ρ ^ 2 → (t-s)/2 ≤ A t - A s)
    (ha₀ : A 0 = 0) (hA : ∀ t ∈ Ioc 0 ((1+B)*ρ^2), ContinuousAt A t)
    (has : Tendsto (fun t => A t / t) (𝓝[>] 0) (𝓝 1))
    (htrial : ∃ q ∈ trialValues U A B ρ, K/2 < q)
    (hupper : ∀ x (u : Lp E 2 intervalLaw), u ∈ feasible intervalLaw ρ →
      (∫ t, U x (u t) ∂intervalLaw) ≤ C * A (cost intervalLaw id B u))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x (u : Lp E 2 intervalLaw),
      u ∈ feasible intervalLaw ρ → cost intervalLaw id B u ≤ d →
        (∫ t, U x (u t) ∂intervalLaw) ≤ (K+2*ε)/2 * cost intervalLaw id B u) :
    let m := sSup (trialValues U A B ρ)
    K/2 < m ∧ m ≤ C ∧
    (∀ x (u : ℝ → E), AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, U x (u t) ∂intervalLaw) ≤ m * A (cost intervalLaw id B u)) ∧
    ∃ x, ∃ u : Lp E 2 intervalLaw, u ∈ feasible intervalLaw ρ ∧ 0 < cost intervalLaw id B u ∧
      (∫ t, U x (u t) ∂intervalLaw) = m * A (cost intervalLaw id B u) := by
  intro m
  let P (u : Lp E 2 intervalLaw) := cost intervalLaw id B u
  have hrange (u : Lp E 2 intervalLaw) (hu : u ∈ feasible intervalLaw ρ) :
      P u ∈ Icc 0 ((1+B)*ρ^2) := profile_cost_range hB (Lp.memLp u) hu.2
  have hpos (u : Lp E 2 intervalLaw) (hu : u ∈ feasible intervalLaw ρ) (hp : 0 < P u) :
      0 < A (P u) := by linarith only [ha 0 _ le_rfl hp.le (hrange u hu).2,ha₀,hp]
  have hup : ∀ q ∈ trialValues U A B ρ, q ≤ C := by
    rintro _ ⟨x,u,hu,hp,rfl⟩
    exact (div_le_iff₀ (hpos u hu hp)).mpr (hupper x u hu)
  obtain ⟨q,hq,hq'⟩ := htrial
  have hne : (trialValues U A B ρ).Nonempty := ⟨q,hq⟩
  have hbb : BddAbove (trialValues U A B ρ) := ⟨C,fun _ => hup _⟩
  have hgt : K/2 < m := hq'.trans_le (le_csSup hbb hq)
  have hm : 0 < m := (half_pos hK).trans hgt
  have hmax (x) (u : Lp E 2 intervalLaw) (hu : u ∈ feasible intervalLaw ρ) :
      (∫ t, U x (u t) ∂intervalLaw) ≤ m * A (P u) := by
    rcases (hrange u hu).1.eq_or_lt with hz|hp
    · have he : A (P u) = 0 := (congrArg A hz.symm).trans ha₀
      have hh := hupper x u hu
      change _ ≤ C*A (P u) at hh
      simpa only [he,mul_zero] using hh
    exact (div_le_iff₀ (hpos u hu hp)).mp
      (le_csSup hbb (show _ ∈ trialValues U A B ρ from ⟨x,u,hu,hp,rfl⟩))
  refine ⟨hgt,csSup_le hne hup,?_,?_⟩
  · intro x u hu hz hb
    have hv : MemLp u 2 intervalLaw := MemLp.of_bound hu ρ hb
    have he := hv.coeFn_toLp
    have hf' : hv.toLp u ∈ feasible intervalLaw ρ := by
      refine ⟨(integral_congr_ae he).trans hz,?_⟩
      filter_upwards [he,hb] with t he' hb'
      rwa [he']
    have h := hmax x _ hf'
    dsimp only [P] at h
    rwa [profile_cost_congr he,integral_congr_ae (he.mono fun _ ht => congrArg (U x) ht)] at h
  obtain ⟨s,_,hs,hmem⟩ := exists_seq_tendsto_sSup hne hbb
  change Tendsto s atTop (𝓝 m) at hs
  change ∀ n, ∃ x, ∃ u : Lp E 2 intervalLaw, u ∈ feasible intervalLaw ρ ∧ 0 < P u ∧
    (∫ t, U x (u t) ∂intervalLaw) / A (P u) = s n at hmem
  choose x u hu hp he using hmem
  obtain ⟨⟨y,p⟩,⟨_,hp'⟩,j,hj,ht⟩ :=
    (isCompact_univ.prod (isCompact_Icc (a:=0) (b:=(1+B)*ρ^2))).tendsto_subseq
      (x:=fun n => (x n,P (u n))) (fun n => ⟨mem_univ _,hrange _ (hu n)⟩)
  have hP : Tendsto (fun n => P (u (j n))) atTop (𝓝 p) := (continuous_snd.tendsto (y,p)).comp ht
  have hseq : Tendsto (fun n => (∫ t, U (x (j n)) (u (j n) t) ∂intervalLaw) /
      A (P (u (j n)))) atTop (𝓝 m) :=
    (hs.comp hj.tendsto_atTop).congr fun n => (he (j n)).symm
  have hpositive : 0 < p := by
    by_contra! h
    have h0 := hP
    rw [le_antisymm h hp'.1] at h0
    apply exclude_zero_scale (fun n => hp (j n))
      (fun n => hpos _ (hu (j n)) (hp (j n)))
      (has.comp (tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall (fun n => hp (j n))⟩)) hseq hgt _ h0
    intro ε hε
    obtain ⟨d,hd,h⟩ := hsmall ε hε
    exact ⟨d,hd,fun n => h _ _ (hu (j n))⟩
  have hlim : Tendsto (fun n => ∫ t, U (x (j n)) (u (j n) t) ∂intervalLaw)
      atTop (𝓝 (m * A p)) := by
    have ht' := (hA p ⟨hpositive,hp'.2⟩).tendsto.comp hP
    exact (hseq.mul ht').congr fun n => div_mul_cancel₀ _ (hpos _ (hu (j n)) (hp (j n))).ne'
  have hfixed := freeze_profile_center hU hjU (x:=x ∘ j) (y:=y) (hx:=(continuous_fst.tendsto (y,p)).comp ht) (u:=u ∘ j) (fun n => hu (j n)) hlim
  have hz : MemLp (id : ℝ → ℝ) 2 intervalLaw := intervalLaw_memLp
  have hsecond : (∫ x, (id x)^2 ∂intervalLaw) = √(1/3)^2 :=
    intervalLaw_second.trans (Real.sq_sqrt (by norm_num)).symm
  have hg : C < 2 * (m/2) * (1+B) := hgap.trans (by
    rw [show 2 * (m/2) = m by ring]; exact mul_lt_mul_of_pos_right hgt (by positivity))
  have hA' : ContinuousAt (fun t => m * A t) p := by
    exact continuousAt_const.mul (hA p ⟨hpositive,hp'.2⟩)
  obtain ⟨v,hv,_,_,_,_,hv',hev⟩ := attain_l2 (A:=fun t => m * A t) hz
    (by positivity) hsecond hρ.le hB hL (hU y) (hl y) (hf y) (fun s t hs0 hst ht' => by
      linarith only [mul_le_mul_of_nonneg_left (ha s t hs0 hst ht') hm.le])
    hg hpositive hA' (hmax y) (u ∘ j) (fun n => hu (j n)) hP hfixed
  exact ⟨y,v,hv,hv',hev⟩

end MAKH.Profile
