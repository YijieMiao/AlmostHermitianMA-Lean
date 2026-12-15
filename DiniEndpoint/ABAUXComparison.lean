module
public import DiniEndpoint.ABAUXRefine
/-!
# Passage from the two local estimates to smooth comparison

The two remaining estimates are explicitly named in LocalBounds.
The chain, its data, the first loss, the upper bound on the scores
and the locations of the contact points are constructed below.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {R T D L U δ D₀ C₁ : ℝ} {Ω : ℝ → ℝ}

theorem small_scales (hΩ : CommonModulus Ω R) (hD : 0 < D₀)
    (hδ : 0 < δ) (hT : 0 < T) (D L U C₁ : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc 0 r₀,
      r ≤ δ ∧ D₀*r ≤ R^2 ∧ D₀*r ≤ T^2 ∧ D₀*r ≤ 1 ∧
      ∀ N : ℕ, C₁ * (∑ j ∈ Finset.range N, beta Ω D₀ r N j) < 1 ∧
        ∀ j < N, let b := beta Ω D₀ r N j
          b ≤ δ ∧ b ≤ 1 ∧ D*b ≤ 1 ∧ 2*L*U*b ≤ 1/8 := by
  let a := 1+|C₁|+|D|+|2*L*U|
  have ha : 0 < a := by unfold a; positivity
  have h1 : 1 ≤ a := by unfold a; linarith [abs_nonneg C₁,abs_nonneg D,abs_nonneg (2*L*U)]
  have h₂ : D ≤ a := by unfold a; linarith [abs_nonneg C₁,le_abs_self D,abs_nonneg (2*L*U)]
  have h₃ : 2*L*U ≤ a := by unfold a; linarith [abs_nonneg C₁,abs_nonneg D,le_abs_self (2*L*U)]
  have h₄ : C₁ ≤ a := by unfold a; linarith [le_abs_self C₁,abs_nonneg D,abs_nonneg (2*L*U)]
  have hε : 0 < min δ (1/8/a) := by positivity
  obtain ⟨r₁,hr₁,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (sum_small hΩ.positive hD hΩ.mono hΩ.nonnegative hΩ.dini hε)
  have hr := hΩ.positive
  refine ⟨min (min δ r₁) (min (R^2/D₀) (min (T^2/D₀) (1/D₀))),lt_min (lt_min hδ hr₁)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))),?_⟩
  intro r h
  obtain ⟨hδ',hr₁'⟩ := le_min_iff.mp (le_min_iff.mp h.2).1
  obtain ⟨hR',hT',hD'⟩ := (show _ ∧ _ ∧ _ from
    ⟨(le_min_iff.mp (le_min_iff.mp h.2).2).1,le_min_iff.mp (le_min_iff.mp (le_min_iff.mp h.2).2).2⟩)
  have hle : D₀*r ≤ R^2 := by rw [mul_comm]; exact (le_div_iff₀ hD).mp hR'
  refine ⟨hδ',hle,by rw [mul_comm]; exact (le_div_iff₀ hD).mp hT',
    by rw [mul_comm]; exact (le_div_iff₀ hD).mp hD',?_⟩
  intro N
  let s := ∑ j ∈ Finset.range N, beta Ω D₀ r N j
  have hs : s < min δ (1/8/a) := hh (show r ∈ Ioc 0 r₁ from ⟨h.1,hr₁'⟩) N
  have hb := beta_nonneg hΩ.positive hD h.1 hle hΩ.nonnegative N
  have hs₀ : 0 ≤ s := Finset.sum_nonneg (fun i _ => hb i)
  have hs₁ : a*s < 1/8 := by rw [mul_comm]; exact (lt_div_iff₀ ha).mp (lt_min_iff.mp hs).2
  refine ⟨(mul_le_mul_of_nonneg_right h₄ hs₀).trans_lt (by linarith only [hs₁]),?_⟩
  intro j hj
  have hjs : beta Ω D₀ r N j ≤ s :=
    Finset.single_le_sum (fun i _ => hb i) (Finset.mem_range.mpr hj)
  exact ⟨hjs.trans (lt_min_iff.mp hs).1.le,
    (le_mul_of_one_le_left (hb j) h1).trans
      ((mul_le_mul_of_nonneg_left hjs ha.le).trans (by linarith only [hs₁])),
    (mul_le_mul h₂ hjs (hb j) ha.le).trans (by linarith only [hs₁]),
    (mul_le_mul h₃ hjs (hb j) ha.le).trans hs₁.le⟩

/-- Fixed constants for the two estimates. Their thresholds are chosen
before any individual solution, as required in smooth comparison. -/
def LocalBounds (n : ℕ) (hw : IsPositiveForm J ωg) (Ω : ℝ → ℝ) (C B : ℝ) : Prop :=
  ∃ (p : ℕ) (κ A D₀ c₁ C₁ δ H D G L U Q S W Z c : ℝ),
    0 < D₀ ∧ 0 < c₁ ∧ 0 ≤ C₁ ∧ 0 < δ ∧
    initialBound p A C + 3 < c₁*D₀ ∧ initialBound p A C + 1 ≤ H ∧
    DiskParameters p κ A C B H D G L U Q ∧
    Choices p S W L U Z c ∧ JetEstimate n hw H B G ∧
    EndpointDecrease n hw Ω p κ A C B D₀ c₁ C₁ δ ∧
    ContactAtDisk n hw Ω p κ A C B D₀ H D G L U Q S W Z c δ

theorem smooth_comparison (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace 𝓘(ℝ,E) y), ωg y X (J y Y) = inner ℝ X Y)
    (A₀ : ℝ) (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hlocal : ∀ (w : ℝ → ℝ) (C B : ℝ), CommonModulus w R →
      1 ≤ C → 1 ≤ B → LocalBounds n hw w C B) :
    SmoothComparison n hw hχ A₀ R Ω := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨w,hΩ,hlog⟩ := common_log hd hJ hw hχ hR hm hnn hi
  obtain ⟨C,hC,hlarge⟩ := original_large hd hn hJ hw hχ hg R A₀ Ω hi
  obtain ⟨rreg,B,hrreg,hB,hgen⟩ := regularized_chains hd hn hJ hw hg
  obtain ⟨p,κ,A,D₀,c₁,C₁,δ,H,D,G,L,U,Q,S,W,Z,c,hD,hc₁,hC₁,hδ,hdec,hlev,hpar,
    hchoices,hjets,hdr,hcontact⟩ := hlocal w C B hΩ hC hB
  obtain ⟨r₀,hr₀,hsm⟩ := small_scales hΩ hD hδ hrreg D L U C₁
  obtain ⟨B₀,hB₀,hscale⟩ := hlarge r₀ hr₀
  refine ⟨w,D₀,B₀,C₁,p,S,W,L,U,Z,c,hΩ.mono,hΩ.nonnegative,hΩ.dini,hD,by linarith,
    hC₁,hchoices,?_⟩
  intro o F b hF ha hmod ho hs hhigh
  obtain ⟨g,hg₀,hgs,hgo⟩ := hlog o F b hF hmod ho hs
  obtain ⟨hbase,hsmall⟩ := hscale o F g b ha hmod hs hg₀ hhigh
  let K := topScale E o
  let P := gradScale E o
  let T := D₀*(P/K)
  have hK : 0 < K := (by norm_num : (0:ℝ) < 2).trans_le hbase.size
  have hP := zero_lt_one.trans_le hbase.positive
  have hT := mul_pos hD hsmall.1
  obtain ⟨hδ',ht,hr,hu,hcost⟩ := hsm _ hsmall
  obtain ⟨f,V,hf,hV,_,htend⟩ := hgen o g hg₀ hgs.continuous w R T hR hT hr ht
    hΩ.mono hΩ.nonnegative (fun s hs => hgo s ⟨hs.1,hs.2.trans
      (Real.sqrt_le_iff.mpr ⟨hR.le,ht⟩)⟩)
  let Y := fun N i => maximum E p K P κ A C (V N i)
  have hlast : ∀ᶠ N in atTop, LastStep (Y N) (beta w D₀ (P/K) N) C₁ N := by
    filter_upwards [hdr o g f V P K hbase hg₀ hgs hδ' hf hV,eventually_gt_atTop 0] with N h hN
    exact last_step (V:=V) hbase hΩ hD ht hc₁ hC₁ hpar.amplitude hpar.kappa hdec (hV N) hN h
  have h₀ := initial_maximum hbase p hpar.amplitude hpar.kappa
  obtain ⟨x,X,hX,hx⟩ := (max_attained ho p K P κ A C).2.2
    (lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1) h₀.1)
  have hcap : ∀ᶠ N in atTop, Y N 1 ≤ H := by
    filter_upwards [hlast] with N h
    have hstart : Y N 0 ≤ initialBound p A C := by unfold Y; rw [(hV N).initial]; exact h₀.2
    exact (h.improved hC₁ (hcost N).1 h.positive).le.trans
      ((add_le_add hstart le_rfl).trans hlev)
  refine ⟨K,hK,hbase.hess.trans (mul_le_mul_of_nonneg_right hB₀ hK.le),Y,?_,?_⟩
  · exact first_drop (U:=fun N => V N 1) hpar.exponent hK hP hpar.kappa.1 ho
      (Eventually.of_forall fun N => (hV N).smooth 1) htend X hX
      (Eventually.of_forall (fun N => by unfold Y; rw [(hV N).initial]; exact hx.symm))
      (Eventually.of_forall fun N => (max_attained ((hV N).smooth 1) p K P κ A C).2.1) hcap
  filter_upwards [hlast] with N h
  exact refinement (V:=V) hd hn hJ hbase hg₀ hf hΩ hD ht hu hjets hpar hlev
    (hV N) h hcontact hδ' hC₁ (hcost N).1 (hcost N).2

end MAKH.AB.Auxiliary
