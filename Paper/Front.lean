module
public import DiniEndpoint
public import MAKH.SectionTwoCompact
public import MAKH.SectionTwoNormalization
public import MAKH.SectionTwoDensity
public import MAKH.SectionTwoClassical
public import MAKH.PaperHolder
public import MAKH.PaperTrace
public import MAKH.TorusOperator
public import MAKH.MollifyData
public import Mathlib.Util.AssertNoSorry

/-! Eight-section manuscript, Sections 1 to 4. The small-scale result
uses only the common modulus of the potentials and the upper bound on
the largest real eigenvalue. It is valid without Dini regularity. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Front
open MAKH.AH MAKH.GeoPath MAKH.AB.Auxiliary
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
    {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

/-- Interpolation with a one-sided Hessian bound. Test the geodesics
starting with sX and -sX. No lower bound on the Hessian is needed. -/
theorem top_interpolation [NeZero (finrank ℝ E)] {u : M → ℝ}
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hosc : ∀ x y, dist x y ≤ s → |u x - u y| ≤ a)
    {K : ℝ} (hk : 0 < K) (hle : topScale E u ≤ K) (x : M) :
    ‖mfderiv I₀ 𝓘(ℝ) u x‖ ≤ a/s + K*s/2 := by
  have hh (y : M) (X : TangentSpace I₀ y) :
      hessian I₀ u y X X ≤ K * ‖X‖^2 := by
    by_cases hx : X = 0
    · simp [hx,hessian_def]
    let Y := ‖X‖⁻¹ • X
    have hY : ‖Y‖ = 1 := by simp [Y,norm_smul,hx]
    have hyy := (top_attained hu).2 y Y hY
    have he : hessian I₀ u y X X = hessian I₀ u y Y Y * ‖X‖^2 := by
      conv_lhs =>
        rw [show X = ‖X‖ • Y from (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _).symm]
      rw [hessian_def,hessian_def,map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [hyy,hle]) (sq_nonneg _)
  have one (Z : TangentSpace I₀ x) (hZ : ‖Z‖ = 1) :
      -(a/s+K*s/2) ≤ mvfderiv I₀ u x Z := by
    have h := geodesic_upper hu (s • Z) (fun y _ => hh y)
    have hd := dist_riemannianExp_le (I:=I₀) (M:=M) x (s • Z)
    simp only [map_smul,smul_eq_mul,norm_smul,hZ,mul_one,
      Real.norm_of_nonneg hs.le] at h hd
    have low := (abs_le.mp (hosc _ _ hd)).2
    apply le_of_mul_le_mul_left _ hs
    rw [mul_neg,mul_add,mul_div_cancel₀ _ hs.ne']
    linarith only [h,low]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro X hX
  rw [norm_tangentSpace_vectorSpace,← mvfderiv_apply_eq_mfderiv_apply,Real.norm_eq_abs]
  have hn := one (-X) (by simpa using hX)
  rw [map_neg] at hn
  exact abs_le.mpr ⟨one X hX,neg_le_neg_iff.mp hn⟩

/-- Uniform version of P/K → 0 in Section 3.1. K is one plus the largest
eigenvalue. The threshold is chosen before the datum and the solution. -/
theorem ratio_small_of_compactness (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (A δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u F : M → ℝ) (b : ℝ),
      ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u F b → (∀ x, |F x| ≤ A) →
      B < topScale E u → gradScale E u / topScale E u < δ := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨θ,_,hm,_,hl,h⟩ := Abp.modulus_via_h1 hd hJ hw hχ hg A
  obtain ⟨r,hr,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hl.eventually (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity)))
  refine ⟨max (2/δ) (δ/2/r^2),lt_max_of_lt_left (by positivity),?_⟩
  intro u F b hu hsol hA hbig
  let K := topScale E u
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hbig
  have hk : 0 < K := lt_trans (by positivity) h₁
  let s := Real.sqrt (δ/2/K)
  have hs : 0 < s := by unfold s; positivity
  have he : K*s^2 = δ/2 := by
    unfold s
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hk.ne']
  have hsr : s ≤ r := by
    have hh := (div_lt_iff₀ (show 0 < r^2 from pow_pos hr 2)).mp h₂
    apply le_of_sq_le_sq _ hr.le
    exact le_of_mul_le_mul_left (he.trans_le hh.le) hk
  have hθ : θ s < δ/4 := ht (show s ∈ Ioc 0 r from ⟨hs,hsr⟩)
  have ho (x y : M) (hdist : dist x y ≤ s) : |u x - u y| ≤ δ/4 :=
    ((h ⟨u,hu⟩ F b hsol hA x y).trans (hm hdist)).trans hθ.le
  have hgrad (x : M) : ‖mfderiv I₀ 𝓘(ℝ) u x‖ ≤ K*s := by
    refine (top_interpolation hu hs (by positivity) ho hk le_rfl x).trans ?_
    change δ/4/s + K*s/2 ≤ K*s
    rw [← le_sub_iff_add_le,div_le_iff₀ hs]
    linarith only [he]
  let g := ⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖
  have hgs : g ≤ K*s := ciSup_le hgrad
  have hn' : 0 ≤ g :=
    (norm_nonneg (mfderiv I₀ 𝓘(ℝ) u (Classical.arbitrary M))).trans (le_ciSup
      (show BddAbove (range fun x => ‖mfderiv I₀ 𝓘(ℝ) u x‖) from
        ⟨K*s,forall_mem_range.mpr hgrad⟩) (Classical.arbitrary M))
  have hg' : g^2 ≤ K*(δ/2) := by
    refine (pow_le_pow_left₀ hn' hgs 2).trans_eq ?_
    rw [← he]
    ring
  change (1 + g^2)/K < δ
  rw [div_lt_iff₀ hk]
  linarith only [hg',(div_lt_iff₀ hδ).mp h₁]


open MAKH.TwoPoint MAKH.ABDyadic MAKH.Profile MAKH.Intrinsic MeasureTheory
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000
variable {R : ℝ} {Ω : ℝ → ℝ}

/-- Section 3.1. A large largest eigenvalue controls the whole Hessian.
The threshold depends on the desired smallness of P/K and the C⁰ data. -/
theorem original_large_of_compactness (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 2 ≤ B ∧ ∀ (u F f : M → ℝ) (b : ℝ),
      (∀ x, |F x| ≤ A) → solution n hw hχ u F b →
      LogVolume n hw u f → B < topScale E u →
      Original E u (gradScale E u) (topScale E u) C ∧
      gradScale E u / topScale E u ∈ Ioc 0 δ := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨G,hG,hg'⟩ := Abp.c0_uniform μ hd hJ hw hχ A
  obtain ⟨H,_,hh⟩ := top_controls_hessian (n:=n) hJ hw hg
  refine ⟨G+1,by linarith,?_⟩
  intro δ hδ
  obtain ⟨T,_,hratio⟩ := ratio_small_of_compactness hd hn hJ hw hχ hg A (min 1 δ)
    (lt_min one_pos hδ)
  refine ⟨max T (2+H^2),le_max_of_le_right (by linarith [sq_nonneg H]),?_⟩
  intro u F f b ha hs hu hlarge
  obtain ⟨ht,hk⟩ := max_lt_iff.mp hlarge
  have hk' : 2 ≤ topScale E u := by linarith [sq_nonneg H]
  have hk₀ : 0 < topScale E u := by linarith
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp (hratio u F b hu.1 hs ha ht)
  have hp : 1 ≤ gradScale E u := le_add_of_nonneg_right (sq_nonneg _)
  have hpk : gradScale E u ≤ topScale E u := (div_lt_one hk₀).mp hr₁ |>.le
  have hv (x : M) : |u x| ≤ G := abs_le.mpr ⟨(hg' u F b hs ha x).1,
    (hg' u F b hs ha x).2.trans hG.le⟩
  let g := ⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖
  have hosc (x y : M) (_ : dist x y ≤ 1) : |u x-u y| ≤ G+G :=
    (abs_sub _ _).trans (add_le_add (hv x) (hv y))
  have hnorm (x : M) : ‖mfderiv I₀ 𝓘(ℝ) u x‖ ≤ g :=
    le_ciSup (show BddAbove (range fun y => ‖mfderiv I₀ 𝓘(ℝ) u y‖) from
      ⟨_,forall_mem_range.mpr (top_interpolation hu.1 one_pos (by positivity)
        hosc hk₀ le_rfl)⟩) x
  let x := Classical.arbitrary M
  have hg₀ : 0 ≤ g := (norm_nonneg (mfderiv I₀ 𝓘(ℝ) u x)).trans (hnorm x)
  refine ⟨⟨hu.1,rfl,hk',hp,hpk,?_,?_,?_⟩,div_pos (zero_lt_one.trans_le hp) hk₀,hr₂.le⟩
  · intro y
    simpa using hv y
  · intro y
    exact (mvf_bound (hnorm y)).trans (Real.le_sqrt_of_sq_le
      (show g^2 ≤ gradScale E u from le_add_of_nonneg_left one_pos.le))
  · have hest := hh u f g hu hg₀ (fun y => mvf_bound (hnorm y))
    change 1+g^2 ≤ topScale E u at hpk
    linarith only [hk,hpk,hest,sq_nonneg (g-H)]

/-- Sections 3–5. The comparison chain and endpoint estimates follow
ABAUXComparison. Here we start from the scale of the largest eigenvalue,
use compactness for the small ratio and exclude refinements directly. -/
theorem smooth_top_of_compactness (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace 𝓘(ℝ,E) y), ωg y X (J y Y) = inner ℝ X Y)
    (A₀ : ℝ) (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    : ∃ B : ℝ, 2 ≤ B ∧ ∀ (u F : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ F →
      (∀ x, |F x| ≤ A₀) → IsDataModulus F Ω R → ContMDiff I₀ 𝓘(ℝ) ∞ u →
      solution n hw hχ u F b → topScale E u ≤ B := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨w,hΩ,hlog⟩ := common_log hd hJ hw hχ hR hm hnn hi
  obtain ⟨C,hC,hlarge⟩ := original_large_of_compactness hd hn hJ hw hχ hg A₀
  obtain ⟨rreg,B,hrreg,hB,hgen⟩ := regularized_chains hd hn hJ hw hg
  obtain ⟨p,κ,A,D₀,c₁,C₁,δ,H,D,G,L,U,Q,S,W,Z,c,hD,hc₁,hC₁,hδ,hdec,hlev,hpar,
    hchoices,hjets,hdr,hcontact⟩ := local_bounds hd hn hJ hw hg hΩ hC hB
      (disk_estimates hd hn hJ hw hg (graph_bounds hd hn hJ hw hg))
  obtain ⟨r₀,hr₀,hsm⟩ := small_scales hΩ hD hδ hrreg D L U C₁
  obtain ⟨r₁,hr₁,hexcl⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (no_refinement (E × E) hchoices hC₁ hD hR hΩ.mono hΩ.nonnegative hΩ.dini)
  obtain ⟨B₀,hB₀,hscale⟩ := hlarge (min r₀ r₁) (lt_min hr₀ hr₁)
  refine ⟨B₀,hB₀,?_⟩
  intro o F b hF ha hmod ho hs
  by_contra! hhigh
  obtain ⟨g,hg₀,hgs,hgo⟩ := hlog o F b hF hmod ho hs
  obtain ⟨hbase,hsmall⟩ := hscale o F g b ha hs hg₀ hhigh
  let K := topScale E o
  let P := gradScale E o
  let T := D₀*(P/K)
  have hK : 0 < K := (by norm_num : (0:ℝ) < 2).trans_le hbase.size
  have hP := zero_lt_one.trans_le hbase.positive
  have hT := mul_pos hD hsmall.1
  obtain ⟨hδ',ht,hr,hu,hcost⟩ := hsm (P/K) ⟨hsmall.1,hsmall.2.trans (min_le_left _ _)⟩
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
  refine hexcl (show P/K ∈ Ioc 0 r₁ from ⟨hsmall.1,hsmall.2.trans (min_le_right _ _)⟩)
    ⟨Y,?_,?_⟩
  · exact first_drop (U:=fun N => V N 1) hpar.exponent hK hP hpar.kappa.1 ho
      (Eventually.of_forall fun N => (hV N).smooth 1) htend X hX
      (Eventually.of_forall (fun N => by unfold Y; rw [(hV N).initial]; exact hx.symm))
      (Eventually.of_forall fun N => (max_attained ((hV N).smooth 1) p K P κ A C).2.1) hcap
  filter_upwards [hlast] with N h
  exact refinement (V:=V) hd hn hJ hbase hg₀ hf hΩ hD ht hu hjets hpar hlev
    (hV N) h hcontact hδ' hC₁ (hcost N).1 (hcost N).2


/-- The smooth real Hessian estimate without a prescribed trace or a
prior gradient estimate. All geometric inputs come from the background. -/
theorem smooth_hessian_of_compactness (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (A : ℝ) (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ F →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ContMDiff I₀ 𝓘(ℝ) ∞ u →
      solution n hw hχ u F b → hessianSup (E:=E) u ≤ C := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨B,hB,h⟩ := smooth_top_of_compactness hd hn hJ hw hχ hg A hR hm hnn hi
  have hb : 0 < B := by linarith
  obtain ⟨θ,hθ,hmono,_,_,hc⟩ := Abp.lemma_2_1 hd hJ hw hχ A
  obtain ⟨G,hG⟩ := (background_ratio hd hJ hw hχ).exists
  obtain ⟨H,hH,hh⟩ := top_controls_hessian (n:=n) hJ hw hg
  let D := θ 1/1+B*1/2
  have hd' : 0 ≤ D := by unfold D; have := hθ 1; positivity
  refine ⟨B+1+D*H,by positivity,?_⟩
  intro u F b hF ha hmod hu hs
  have hK := h u F b hF ha hmod hu hs
  have hgrad := top_interpolation hu one_pos (hθ 1)
    (fun x y hxy => (hc u F b hs ha x y).trans (hmono hxy)) hb hK
  exact (hh u _ D (initial_volume hu hs hG) hd' fun y => mvf_bound (hgrad y)).trans
    (by linarith only [hK])

/-- Proposition 3.1, including both (1.3) and (1.4) with a single
constant, and without a separate smoothness assumption on the datum. -/
theorem smooth_apriori (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    {A : ℝ} (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ),
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ContMDiff I₀ 𝓘(ℝ) ∞ u →
      solution n hw hχ u F b → ReferenceBounds J ωg χ C u ∧
      ∃! τ, TraceDensity n hw hχ u τ ∧ |b| + (⨆ x, |u x|) +
        (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) + hessianSup (E:=E) u + (⨆ x, τ x) ≤ C := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨H,hH,hh⟩ := smooth_hessian_of_compactness hd hn hJ hw hχ hg A hR hm hnn hi
  obtain ⟨B,hB,hk⟩ := smooth_top_of_compactness hd hn hJ hw hχ hg A hR hm hnn hi
  have hb : 0 < B := by linarith
  obtain ⟨G,hG,hbnd⟩ := AH.normalization hd hJ hw hχ
  obtain ⟨L,hl⟩ := (isCompact_range (background_ratio_smooth hd hJ hw hχ hG).continuous.abs).bddAbove
  obtain ⟨D,hD,htr⟩ := trace_converse hd hJ hw hχ hg
  let T := D*(1+H)
  obtain ⟨Z,hZ,href⟩ := Frozen.reference_of_trace hd hJ hw hχ A T
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨U,hU,hval⟩ := Abp.c0_uniform μ hd hJ hw hχ A
  let P := (U+U)/1+B*1/2
  let C := max Z (A+L+U+P+H+T)
  refine ⟨C,hZ.trans_le (le_max_left _ _),?_⟩
  intro u F b ha hmod hu hs
  have hF := smooth_data hd hJ hs hu
  have hess := hh u F b hF ha hmod hu hs
  obtain ⟨τ,hτ⟩ := (trace_exists hd hJ hw hχ u).exists
  have ht (x : M) : τ x ≤ T := (le_abs_self _).trans
    (htr u τ H hs.1 hτ hH.le ((hessianSup_le_iff hu hH.le).mp hess) x)
  refine ⟨href C (le_max_left _ _) u F b τ hs ha hτ ht,τ,⟨hτ,?_⟩,
    fun _ ht' => (trace_exists hd hJ hw hχ u).unique ht'.1 hτ⟩
  obtain ⟨x,y,_,_,hx,hy⟩ := hbnd u F b hs
  have hab : |b| ≤ A+L := by
    have h₁ : |G x| ≤ L := hl (mem_range_self x)
    have h₂ : |G y| ≤ L := hl (mem_range_self y)
    exact abs_le.mpr ⟨by linarith only [hx,(abs_le.mp h₁).1,(abs_le.mp (ha x)).2],
      by linarith only [hy,(abs_le.mp h₂).2,(abs_le.mp (ha y)).1]⟩
  have hv (z : M) : |u z| ≤ U :=
    abs_le.mpr ⟨(hval u F b hs ha z).1,(hval u F b hs ha z).2.trans hU.le⟩
  have hgrad (z : M) : ‖mfderiv I₀ 𝓘(ℝ) u z‖ ≤ P :=
    top_interpolation hu one_pos (by positivity)
      (fun a b _ => (abs_sub _ _).trans (add_le_add (hv a) (hv b))) hb
      (hk u F b hF ha hmod hu hs) z
  exact le_max_of_le_right
    (add_le_add (add_le_add (add_le_add (add_le_add hab (ciSup_le hv))
      (ciSup_le hgrad)) hess) (ciSup_le ht))


open MAKH.Mollify

omit [ConnectedSpace M] in
/-- Lemma 2.2. The same smooth sequence works for the given majorant
and for every global Hölder exponent of F. The scaling constant is fixed
before F, Ω, R and the exponent. -/
theorem simultaneous_approximation {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R : ℝ), IsDataModulus F Ω R →
      (∀ x, |F x| ≤ A) →
      (DiniAt Ω R 1 → DiniAt (scaled C Ω) (R/C) 1) ∧
      (DiniAt Ω R (1/2) → DiniAt (scaled C Ω) (R/C) (1/2)) ∧
      ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff I₀ 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧ IsDataModulus (G n) (scaled C Ω) (R/C) ∧
        ∀ H α : ℝ, 0 ≤ H → 0 < α → α ≤ 1 →
        (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
        ∀ x y, |G n x - G n y| ≤
          max (C*(H*C ^ α + 1)) (2*A/(1/C)^α) * dist x y ^ α := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨C,hC,hg⟩ := smooth_approximation (riemannian_chart_distance (E := E) (M := M)) ha
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro F Ω R hm hb
  refine ⟨scaled_dini hC hm.1 hm.2.2.2.1 hm.2.2.1,
    scaled_root_dini hC hm.1 hm.2.2.2.1 hm.2.2.1,?_⟩
  let S (r : ℝ) : Set ℝ := insert 0 {t | ∃ x y, dist x y ≤ r ∧ |F x-F y| = t}
  let w (r : ℝ) := sSup (S r)
  have hmem (r) : (0:ℝ) ∈ S r := mem_insert _ _
  have hbd (r) : BddAbove (S r) := by
    refine ⟨A+A,?_⟩
    rintro _ (rfl|⟨x,y,_,rfl⟩)
    · exact add_nonneg ha ha
    · exact (abs_sub _ _).trans (add_le_add (hb x) (hb y))
  have hw (r) : 0 ≤ w r := le_csSup (hbd r) (hmem r)
  have hle (r) (hr : r ∈ Icc 0 R) : w r ≤ Ω r := by
    apply csSup_le ⟨0,hmem r⟩
    rintro _ (rfl|⟨x,y,hxy,rfl⟩)
    · exact hm.2.2.1 r hr
    · exact (hm.2.2.2.2.2.2 x y (hxy.trans hr.2)).trans
        (hm.2.2.2.1 ⟨dist_nonneg,hxy.trans hr.2⟩ hr hxy)
  have hmod : IsDataModulus F w 1 := by
    refine ⟨one_pos,le_rfl,fun r _ => hw r,?_,?_,?_,?_⟩
    · intro r _ s _ hrs
      apply csSup_le_csSup (hbd s) ⟨0,hmem r⟩
      rintro _ (rfl|⟨x,y,hxy,rfl⟩)
      · exact hmem s
      · exact .inr ⟨x,y,hxy.trans hrs,rfl⟩
    · exact le_antisymm ((hle 0 ⟨le_rfl,hm.1.le⟩).trans_eq hm.2.2.2.2.1) (hw 0)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        hm.2.2.2.2.2.1 (Eventually.of_forall hw) ?_
      filter_upwards [Ioc_mem_nhdsGT hm.1] with r hr using hle r ⟨hr.1.le,hr.2⟩
    · intro x y _
      exact le_csSup (hbd _) (.inr ⟨x,y,le_rfl,rfl⟩)
  obtain ⟨G,hlim,hg'⟩ := hg F w 1 hmod hb
  refine ⟨G,hlim,?_⟩
  intro n
  obtain ⟨hsm,hb',he,hm'⟩ := hg' n
  refine ⟨hsm,hb',he,scaled_modulus hC hm ?_,?_⟩
  · intro x y hxy
    have hxy' := hxy.trans (div_le_div_of_nonneg_right hm.2.1 hc.le)
    apply (hm'.2.2.2.2.2.2 x y hxy').trans
    have hx : C * dist x y ≤ R := by rw [mul_comm]; exact (le_div_iff₀ hc).mp hxy
    exact mul_le_mul_of_nonneg_left (add_le_add (hle _ ⟨by positivity,hx⟩) le_rfl) hc.le
  intro H α hh hα h1 hf x y
  let B := max (C*(H*C ^ α + 1)) (2*A/(1/C)^α)
  have hh' (r : ℝ) (hr : r ∈ Icc 0 1) : w r ≤ H*r^α := by
    apply csSup_le ⟨0,hmem r⟩
    rintro _ (rfl|⟨a,b,hab,rfl⟩)
    · exact mul_nonneg hh (Real.rpow_nonneg hr.1 _)
    · exact (hf a b).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hab hα.le) hh)
  rcases le_total (dist x y) (1/C) with hxy|hxy
  · have hlocal := scaled_holder hC zero_lt_one le_rfl hα h1 hh' _ ⟨dist_nonneg,hxy⟩
    exact ((hm'.2.2.2.2.2.2 x y hxy).trans hlocal).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  have hpow := Real.rpow_le_rpow (by positivity) hxy hα.le
  calc
    _ ≤ |G n x| + |G n y| := abs_sub _ _
    _ ≤ 2*A := by linarith [hb' x, hb' y]
    _ = (2*A / (1/C)^α) * (1/C)^α := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ B * dist x y ^ α :=
      mul_le_mul (le_max_right _ _) hpow (by positivity) (by unfold B; positivity)

end MAKH.AB.Front

-- Checks of the existing results and the new links to the paper.

-- Section 1
assert_no_sorry MAKH.AB.theorem_A
assert_no_sorry MAKH.AB.theorem_B
assert_no_sorry MAKH.AB.smooth_data
assert_no_sorry MAKH.PaperOne.dataBound_iff
assert_no_sorry MAKH.PaperOne.theorem_1_1
assert_no_sorry MAKH.PaperOne.trace_iff_mixed_power
assert_no_sorry MAKH.PaperOne.theorem_1_3_prescribed_trace
assert_no_sorry MAKH.Flat.prescribed_trace_operator_iff
assert_no_sorry MAKH.Flat.torus_controlled_operator
assert_no_sorry MAKH.AH.normalization
assert_no_sorry MAKH.AH.solution_in_frames
assert_no_sorry MAKH.AH.background_ratio
assert_no_sorry MAKH.AH.background_ratio_smooth
assert_no_sorry MAKH.KahlerMass.b_eq_zero_probability
assert_no_sorry MAKH.KahlerMass.b_eq_zero_iff

-- Sections 2.1–2.2
assert_no_sorry MAKH.Intrinsic.real_projection_at
assert_no_sorry MAKH.Intrinsic.hermitian_laplace
assert_no_sorry MAKH.Intrinsic.canonical_eq_div_grad
assert_no_sorry MAKH.Intrinsic.driftVector_trace
assert_no_sorry MAKH.Abp.solution_density
assert_no_sorry MAKH.Abp.background_density
assert_no_sorry MAKH.Abp.trace_identity
assert_no_sorry MAKH.Abp.trace_lower
assert_no_sorry MAKH.Abp.laplace_lower
assert_no_sorry MAKH.Abp.c0_uniform
assert_no_sorry MAKH.Abp.contact_identity
assert_no_sorry MAKH.Abp.contact_projected
assert_no_sorry MAKH.Abp.contact_det_le
assert_no_sorry MAKH.Abp.contact_det_density
assert_no_sorry MAKH.Abp.scaled_contact_det
assert_no_sorry MAKH.Abp.upper_contact_region
assert_no_sorry MAKH.Abp.relative_chart_contact
assert_no_sorry MAKH.Abp.one_sided_integral
assert_no_sorry MAKH.Abp.relative_abp
assert_no_sorry MAKH.Abp.relative_abp_volume
assert_no_sorry MAKH.Abp.estimate_2_3
assert_no_sorry MAKH.Abp.volume_positive
assert_no_sorry MAKH.Abp.estimate_2_3_riemannian
assert_no_sorry MAKH.Abp.global_energy
assert_no_sorry MAKH.Abp.energy_bound
assert_no_sorry MAKH.Abp.h1_bound
assert_no_sorry MAKH.Abp.rellich_h1
assert_no_sorry MAKH.Abp.rellich_smooth
assert_no_sorry MAKH.Abp.solution_subsequence
assert_no_sorry MAKH.Abp.modulus_via_h1
assert_no_sorry MAKH.Abp.lemma_2_1

-- Section 2.3
assert_no_sorry MAKH.Mollify.smooth_average
assert_no_sorry MAKH.Mollify.local_smoothing
assert_no_sorry MAKH.Mollify.riemannian_chart_distance
assert_no_sorry MAKH.Mollify.smooth_approximation
assert_no_sorry MAKH.Mollify.scaled_modulus
assert_no_sorry MAKH.Mollify.scaled_dini
assert_no_sorry MAKH.Mollify.scaled_root_dini
assert_no_sorry MAKH.Mollify.scaled_holder
assert_no_sorry MAKH.Mollify.riemannian_smooth_approximation
assert_no_sorry MAKH.Mollify.riemannian_holder_approximation
assert_no_sorry MAKH.AB.Front.simultaneous_approximation

-- Section 3
assert_no_sorry MAKH.AB.Front.top_interpolation
assert_no_sorry MAKH.AB.Front.ratio_small_of_compactness
assert_no_sorry MAKH.AB.Front.original_large_of_compactness
assert_no_sorry MAKH.AB.Front.smooth_top_of_compactness
assert_no_sorry MAKH.AB.Front.smooth_hessian_of_compactness
assert_no_sorry MAKH.AB.Front.smooth_apriori
assert_no_sorry MAKH.TwoPoint.trace_converse
assert_no_sorry MAKH.TwoPoint.hessianSup_le_iff
assert_no_sorry MAKH.Frozen.reference_of_trace
assert_no_sorry MAKH.AB.Auxiliary.top_attained
assert_no_sorry MAKH.AB.Auxiliary.top_controls_hessian
assert_no_sorry MAKH.AB.Auxiliary.max_attained
assert_no_sorry MAKH.AB.Auxiliary.common_log
assert_no_sorry MAKH.AB.Auxiliary.initial_maximum
assert_no_sorry MAKH.ABScaleFacts.sqrt_integral
assert_no_sorry MAKH.ABScaleFacts.mu_integral
assert_no_sorry MAKH.ABScaleFacts.scale_small
assert_no_sorry MAKH.ABScaleFacts.osc_subadd
assert_no_sorry MAKH.ABScaleFacts.osc_scale
assert_no_sorry MAKH.ABScaleFacts.log_scales
assert_no_sorry MAKH.ABScaleFacts.density_error
assert_no_sorry MAKH.ABScaleFacts.endpoint_bound
assert_no_sorry MAKH.ABScaleFacts.scale_vanish
assert_no_sorry MAKH.ABScaleFacts.vanishing_sums
assert_no_sorry MAKH.ABDyadic.mu_mono
assert_no_sorry MAKH.ABDyadic.mu_pos
assert_no_sorry MAKH.ABDyadic.mu_dini
assert_no_sorry MAKH.ABDyadic.mu_double
assert_no_sorry MAKH.ABDyadic.sum_le_bound
assert_no_sorry MAKH.ABDyadic.bound_tendsto_zero
assert_no_sorry MAKH.ABDyadic.sum_small
assert_no_sorry MAKH.AB.Auxiliary.unit_average
assert_no_sorry MAKH.AB.Auxiliary.scaled_average
assert_no_sorry MAKH.AB.Auxiliary.local_average
assert_no_sorry MAKH.AB.Auxiliary.smooth_bounds
assert_no_sorry MAKH.AB.Auxiliary.partition_average
assert_no_sorry MAKH.AB.Auxiliary.regularize
assert_no_sorry MAKH.AB.Auxiliary.regularized_chains
assert_no_sorry MAKH.AB.Auxiliary.initial_volume
assert_no_sorry MAKH.AB.Auxiliary.contact
assert_no_sorry MAKH.AB.Auxiliary.shift_control
assert_no_sorry MAKH.AB.Auxiliary.one_step
assert_no_sorry MAKH.AB.Auxiliary.solve
assert_no_sorry MAKH.AB.Auxiliary.resolvent
assert_no_sorry MAKH.AB.Auxiliary.time_pos
assert_no_sorry MAKH.AB.Auxiliary.time_le
assert_no_sorry MAKH.AB.Auxiliary.time_double
assert_no_sorry MAKH.AB.Auxiliary.time_first
assert_no_sorry MAKH.AB.Auxiliary.Chain.near
assert_no_sorry MAKH.AB.Auxiliary.chain_exists
assert_no_sorry MAKH.AB.Auxiliary.first_uniform
assert_no_sorry MAKH.AB.Auxiliary.interpolate
assert_no_sorry MAKH.AB.Auxiliary.radius_comparison
assert_no_sorry MAKH.AB.Auxiliary.jet_from_maximum
assert_no_sorry MAKH.AB.Auxiliary.Regularized.scale
assert_no_sorry MAKH.AB.Auxiliary.smooth_mix
assert_no_sorry MAKH.AB.Auxiliary.mix_jet
assert_no_sorry MAKH.AB.Auxiliary.Chain.has_log
assert_no_sorry MAKH.AB.Auxiliary.small_scales

-- Section 4.1
assert_no_sorry MAKH.AB.Largest.normal_smooth
assert_no_sorry MAKH.AB.Largest.normal_extension
assert_no_sorry MAKH.AB.Largest.normal_exists
assert_no_sorry MAKH.AB.Largest.lower_le
assert_no_sorry MAKH.AB.Largest.lower_jets
assert_no_sorry MAKH.AB.Largest.exists_spectrum_with_top
assert_no_sorry MAKH.AB.Largest.Spectrum.correction_loss
assert_no_sorry MAKH.AB.Largest.Spectrum.support_smooth
assert_no_sorry MAKH.AB.Largest.Spectrum.support_le
assert_no_sorry MAKH.AB.Largest.Spectrum.support_zero
assert_no_sorry MAKH.AB.Largest.Spectrum.support_jets
assert_no_sorry MAKH.AB.Largest.Spectrum.support_log_jets
assert_no_sorry MAKH.AB.Largest.moving_center
assert_no_sorry MAKH.AB.Largest.weighted_support
assert_no_sorry MAKH.AB.Peak.spectral_support
assert_no_sorry MAKH.AB.Cov.hess_comm
assert_no_sorry MAKH.AB.Cov.third_eq
assert_no_sorry MAKH.AB.Cov.third_symm
assert_no_sorry MAKH.AB.Cov.third_swap
assert_no_sorry MAKH.AB.Cov.fourth_middle
assert_no_sorry MAKH.AB.Cov.fourth_first
assert_no_sorry MAKH.AB.Cov.fourth_last
assert_no_sorry MAKH.AB.Cov.fourth_exchange
assert_no_sorry MAKH.AB.Cov.second_diagonal
assert_no_sorry MAKH.AB.Cov.second_drift
assert_no_sorry MAKH.AB.Cov.triple_slope_uniform
assert_no_sorry MAKH.AB.Cov.curvature_slope
assert_no_sorry MAKH.AB.Cov.curvature_le
assert_no_sorry MAKH.AB.Cov.nablaR_le
assert_no_sorry MAKH.AB.Cov.errDrift_le
assert_no_sorry MAKH.AB.Cov.errSecond_le
assert_no_sorry MAKH.AB.Cov.second_unit_bounds
assert_no_sorry MAKH.AB.uniform_geo
assert_no_sorry MAKH.AB.local_unitary
assert_no_sorry MAKH.AB.rotate_unitary
assert_no_sorry MAKH.AB.DiagonalGauge.projected
assert_no_sorry MAKH.AB.curve_logD
assert_no_sorry MAKH.AB.curve_diagonal
assert_no_sorry MAKH.AB.Cov.first_drift_le
assert_no_sorry MAKH.AB.DiagonalGauge.first_bound
assert_no_sorry MAKH.AB.DiagonalGauge.mixed_errors
assert_no_sorry MAKH.AB.DiagonalGauge.diagonal_exchange
assert_no_sorry MAKH.AB.Largest.Spectrum.row_exact
assert_no_sorry MAKH.AB.Largest.Spectrum.row_error
assert_no_sorry MAKH.AB.DiagonalGauge.commutation
assert_no_sorry MAKH.AB.DiagonalGauge.log_high
assert_no_sorry MAKH.AB.DiagonalGauge.resolvent
assert_no_sorry MAKH.AB.DiagonalGauge.log_support
assert_no_sorry MAKH.AB.DiagonalGauge.smallError_of_controls
assert_no_sorry MAKH.AB.score_lower
assert_no_sorry MAKH.AB.DiagonalGauge.high_bounds
assert_no_sorry MAKH.AB.DiagonalGauge.S_lower
assert_no_sorry MAKH.AB.DiagonalGauge.high_log_estimate

-- Section 4.2
assert_no_sorry MAKH.AB.Cov.d_speed
assert_no_sorry MAKH.AB.Cov.dd_speed
assert_no_sorry MAKH.AB.DiagonalGauge.rowSize_sq
assert_no_sorry MAKH.AB.DiagonalGauge.bochner_entry
assert_no_sorry MAKH.AB.DiagonalGauge.speed_error
assert_no_sorry MAKH.AB.DiagonalGauge.bochner_error
assert_no_sorry MAKH.AB.DiagonalGauge.L_speed
assert_no_sorry MAKH.AB.DiagonalGauge.L_h
assert_no_sorry MAKH.AB.DiagonalGauge.phase_lower
assert_no_sorry MAKH.AB.DiagonalGauge.phase_energy
assert_no_sorry MAKH.AB.DiagonalGauge.L_weight
assert_no_sorry MAKH.AB.high_absorption
assert_no_sorry MAKH.AB.DiagonalGauge.high_diff
assert_no_sorry MAKH.AB.Auxiliary.weights
assert_no_sorry MAKH.AB.Auxiliary.high_threshold
assert_no_sorry MAKH.AB.Auxiliary.regime
assert_no_sorry MAKH.AB.Auxiliary.gradient_error
assert_no_sorry MAKH.AB.Auxiliary.jets_difference
assert_no_sorry MAKH.AB.Auxiliary.previous_mix
assert_no_sorry MAKH.AB.Auxiliary.previous_weight
assert_no_sorry MAKH.AB.Auxiliary.tangent_weight
assert_no_sorry MAKH.AB.Auxiliary.Regime.coercive_at
assert_no_sorry MAKH.AB.Auxiliary.scalar_diff
assert_no_sorry MAKH.AB.Auxiliary.compare_prior

-- Sections 4.3–4.4
assert_no_sorry MAKH.AB.score_spectrum
assert_no_sorry MAKH.AB.DiagonalGauge.L_nonpos
assert_no_sorry MAKH.AB.Auxiliary.solve_shift
assert_no_sorry MAKH.AB.Auxiliary.relative_open
assert_no_sorry MAKH.AB.Auxiliary.path_open
assert_no_sorry MAKH.AB.Auxiliary.shifted_comparison
assert_no_sorry MAKH.AB.Auxiliary.path_data_bound
assert_no_sorry MAKH.AB.Auxiliary.compact_shift
assert_no_sorry MAKH.AB.Auxiliary.path_closed
assert_no_sorry MAKH.AB.Auxiliary.smooth_solution
assert_no_sorry MAKH.AB.Auxiliary.inverse_path
assert_no_sorry MAKH.AB.Auxiliary.first_scale
assert_no_sorry MAKH.AB.Auxiliary.segment_continuity
assert_no_sorry MAKH.AB.Auxiliary.below_barrier
assert_no_sorry MAKH.AB.Auxiliary.continuation
assert_no_sorry MAKH.AB.Auxiliary.Regime.path_decrease
assert_no_sorry MAKH.AB.Auxiliary.path_step
assert_no_sorry MAKH.AB.Auxiliary.path_induction
assert_no_sorry MAKH.AB.Auxiliary.prefix_control
assert_no_sorry MAKH.AB.Auxiliary.endpoint
assert_no_sorry MAKH.AB.Auxiliary.last_step
assert_no_sorry MAKH.AB.Auxiliary.refinement
assert_no_sorry MAKH.AB.Auxiliary.local_bounds
assert_no_sorry MAKH.AB.Auxiliary.disk_estimates
assert_no_sorry MAKH.AB.Auxiliary.graph_bounds
assert_no_sorry MAKH.AB.no_refinement

#check MAKH.AB.theorem_A
#check MAKH.AB.theorem_B
#check MAKH.AB.Front.simultaneous_approximation
#check MAKH.AB.Front.ratio_small_of_compactness
#check MAKH.AB.Front.smooth_apriori
#check MAKH.AB.DiagonalGauge.high_log_estimate
#check MAKH.AB.Auxiliary.continuation
#print axioms MAKH.AB.Front.simultaneous_approximation
#print axioms MAKH.AB.Front.top_interpolation
#print axioms MAKH.AB.Front.ratio_small_of_compactness
#print axioms MAKH.AB.Front.original_large_of_compactness
#print axioms MAKH.AB.Front.smooth_top_of_compactness
#print axioms MAKH.AB.Front.smooth_hessian_of_compactness
#print axioms MAKH.AB.Front.smooth_apriori
