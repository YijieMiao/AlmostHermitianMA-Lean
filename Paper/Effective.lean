module

public import DiniEndpoint.ABTheorems

@[expose] public section

/-! General nondecreasing upper moduli in Section 8.
The oscillation and convergence arguments of ABSharpSeries require only
the two-scale inequality. We prove this more general version explicitly
and apply it to the effective modulus, which need not be concave. -/

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian

set_option maxHeartbeats 400000

variable {Ω : ℝ → ℝ} {R r₀ ε C γ : ℝ}

variable {X : Type*} {A g e : ℕ → X → ℝ}

private theorem sum_two_eff {f : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hb : ∀ i, |f i| ≤ D)
    (a b : ℕ) (hz : ∀ i, i ≠ a → i ≠ b → f i = 0) (N : ℕ) :
    |∑ i ∈ Finset.range N, f i| ≤ 2 * D := by
  have h (i : ℕ) : |f i| ≤ (if i = a then D else 0) + (if i = b then D else 0) := by
    by_cases ha : i = a
    · rw [ite_eq_left ha]
      exact (hb i).trans (le_add_of_nonneg_right (by split <;> first | exact hD | exact le_rfl))
    by_cases hc : i = b
    · rw [ite_eq_right ha,ite_eq_left hc,zero_add]
      exact hb i
    simp [hz i ha hc,ha,hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> linarith

/-- The same finite constants work for every partial sum. The local
oscillation bound is given in terms of min(1,d/radius), independent of
how the chart distance is represented. -/
theorem LogIncrements.oscillation_scale (h : LogIncrements A g e Ω R ε C)
    (hR : R ∈ Ioc 0 r₀) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hscale : ∀ {ρ d : ℝ}, ρ ∈ Ioc 0 r₀ → d ∈ Icc 0 r₀ →
      Ω ρ * min 1 (d / ρ) ≤ Ω d) (hz : Ω 0 = 0)
    (x y : X) {d : ℝ} (hdist : d ∈ Icc 0 r₀)
    (hg : ∀ i, |g i x - g i y| ≤ C * (ε * Ω (radius R i)) * min 1 (d / radius R i))
    (he' : ∀ i, |e i x - e i y| ≤ C * (ε * Ω (radius R i)) * min 1 (d / radius R i) *
      weight Ω R ε i) (N : ℕ) :
    |A N x - A N y| ≤ C * ε * Ω d * (2 + 16*R/9) := by
  let D := C * ε * Ω d
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC he)
    (hz ▸ hm (left_mem_Icc.mpr (hdist.1.trans hdist.2)) hdist hdist.1)
  have hb (i : ℕ) : C * (ε * Ω (radius R i)) * min 1 (d / radius R i) ≤ D := by
    have hi := Ioc_subset_Ioc_right hR.2 (radius_mem hR.1 i)
    have := mul_le_mul_of_nonneg_left (hscale hi hdist) (mul_nonneg hC he)
    simpa only [D,mul_assoc] using this
  obtain ⟨a,ha⟩ := h.sparse x
  obtain ⟨b,hb'⟩ := h.sparse y
  have h₁ := sum_two_eff (f:=fun i => g i x - g i y) hD
    (fun i => (hg i).trans (hb i)) a b (fun i ia ib => by rw [ha i ia,hb' i ib,sub_self]) N
  have h₂ : |∑ i ∈ Finset.range N, (e i x - e i y)| ≤ D * (16 * R / 9) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_weight hR.1 hd N) hD)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (he' i).trans
      (mul_le_mul_of_nonneg_right (hb i) (weight_bounds hR.1 hd i).1)
  rw [h.formula,h.formula,add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change 2 * D + D * (16*R/9) ≤ D * (2 + 16*R/9)
  exact le_of_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {n : ℕ} {o : M} {w : E} {b K H : ℝ}

/-- The limiting datum in the necessity argument, conditional on the
geometric realization of the cutoffs and the local matrix estimates.
Neither convergence, global membership of the data in the class, nor
the divergence of a second difference is an input. -/
theorem limiting_obstruction_scale {U A g e : ℕ → M → ℝ} (hd : Module.finrank ℝ E = 2*n)
    (hn : 2 ≤ n) (hJ : IsComplexField J) (hw' : ‖w‖ = 1)
    (hR : R ∈ Ioc 0 r₀) (hr : r₀ ≤ 1) (he : 0 < ε) (hg : 0 < γ) (hC : 0 ≤ C)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hscale : ∀ {ρ d : ℝ}, ρ ∈ Ioc 0 r₀ → d ∈ Icc 0 r₀ →
      Ω ρ * min 1 (d / ρ) ≤ Ω d)
    (hz : Ω 0 = 0) (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hdiv : ¬ DiniAt Ω r₀ 1)
    (hδ : ε * Ω R ≤ 1) (hK : C * ε * Ω R * (1 + 16*R/9) ≤ K)
    (hsmall : C * ε * (2 + 16*R/9) ≤ 1)
    (hseq : ∀ j, solution n hw hχ (U j) (A j) b)
    (hu : ∀ j x, |U (j+1) x - U j x| ≤ H * radius R j)
    (hs : Localized U A o)
    (ha : AxisCorrections U o (axis o w) R γ (stretch n Ω R ε))
    (hlog : LogIncrements A g e Ω R ε C)
    (hann : ∀ x y, dist x y ≤ r₀ → ∀ i,
      |g i x - g i y| ≤ C * (ε * Ω (radius R i)) * min 1 (dist x y / radius R i))
    (herr : ∀ x y, dist x y ≤ r₀ → ∀ i,
      |e i x - e i y| ≤ C * (ε * Ω (radius R i)) * min 1 (dist x y / radius R i) *
        weight Ω R ε i) :
    (∀ j, (∀ x, |A j x| ≤ K) ∧ IsDataModulus (A j) Ω r₀) ∧
    ∃ F, TendstoUniformly A F atTop ∧ (∀ x, |F x| ≤ K) ∧
      IsDataModulus F Ω r₀ ∧ ¬ ∃ v c, solution n hw hχ v F c := by
  have hr₀ := hR.1.trans_le hR.2
  have hnn : ∀ t ∈ Icc 0 r₀, 0 ≤ Ω t := fun _ ht =>
    hz ▸ hm (left_mem_Icc.mpr hr₀.le) ht ht.1
  have hδ' (i : ℕ) : ε * Ω (radius R i) ∈ Icc 0 1 := by
    have hi := Ioc_subset_Icc_self (Ioc_subset_Ioc_right hR.2 (radius_mem hR.1 i))
    exact ⟨mul_nonneg he.le (hnn _ hi),(mul_le_mul_of_nonneg_left
      (hm hi (Ioc_subset_Icc_self hR) (radius_mem hR.1 i).2) he.le).trans hδ⟩
  have hbound (j : ℕ) (x : M) := (hlog.bound hR hC he.le hδ' hm hz x j).trans hK
  have hosc (j : ℕ) (x y : M) (h : dist x y ≤ r₀) :
      |A j x - A j y| ≤ Ω (dist x y) := by
    have hxy : dist x y ∈ Icc 0 r₀ := ⟨dist_nonneg,h⟩
    apply (hlog.oscillation_scale hR hC he.le hδ' hm hscale hz x y hxy
      (hann x y h) (herr x y h) j).trans
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (hnn _ hxy) hsmall
  refine ⟨fun j => ⟨hbound j,hr₀,hr,hnn,hm,hz,hΩ,hosc j⟩,?_⟩
  obtain ⟨F,hf⟩ := hlog.convergence hR.1 hC hδ' hΩ
  have hsum : Summable (radius R) := (summable_geometric_of_lt_one (by norm_num :
    (0:ℝ) ≤ 1/4) (by norm_num)).mul_left R
  obtain ⟨u,hu'⟩ := uniform_of_summable_increments (hsum.mul_left H) hu
  refine ⟨F,hf,fun x => le_of_tendsto (hf.tendsto_at x).abs
    (Eventually.of_forall fun j => hbound j x),⟨hr₀,hr,hnn,hm,hz,hΩ,?_⟩,?_⟩
  · exact fun x y h => le_of_tendsto ((hf.tendsto_at x).sub (hf.tendsto_at y)).abs
      (Eventually.of_forall fun j => hosc j x y h)
  · exact no_classical_of_cutoffs hd hn hJ hw' hR.1 hR.2 he hg (hm.mono Ioc_subset_Icc_self)
      (fun t ht => hnn t (Ioc_subset_Icc_self ht)) hdiv hseq hu' hf hs ha

end MAKH.ABSharp
open MAKH.ABEffective MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Mollify MAKH.ABSharp
open Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000


open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Metric MAKH.Chart MAKH.Frozen


omit [CompactSpace M] [ConnectedSpace M] in
/-- The original modulus can dominate a smaller modulus on all scales. -/
theorem class_enlarge {F : M → ℝ} {σ : ℝ → ℝ} (hf : IsDataModulus F σ r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hz : Ω 0 = 0) (ht : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (hle : ∀ r ∈ Icc 0 r₀, σ r ≤ Ω r) : IsDataModulus F Ω r₀ := by
  obtain ⟨hr,hr',hn,_,_,_,hb⟩ := hf
  exact ⟨hr,hr',fun r h => (hn r h).trans (hle r h),hm,hz,ht,
    fun x y h => (hb x y h).trans (hle _ ⟨dist_nonneg,h⟩)⟩

/-- For non-Dini effective data the construction is on the original
background at any prescribed point. No continuity off zero is required. -/
theorem effective_sharp
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hz : Ω 0 = 0) (ht : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (hi : ¬ DiniAt (eff Ω) r₀ 1) (o : M) : SharpSequence n hw hχ K r₀ Ω o := by
  have hnn : ∀ t ∈ Icc 0 r₀, 0 ≤ Ω t := fun _ h =>
    hz.symm.le.trans (hm (left_mem_Icc.mpr hr.1.le) h h.1)
  have hme := eff_mono hnn hm
  obtain ⟨Z,H,hH⟩ := build_cutoffs hd hn hJ hw hχ hg hK hr hme (eff_zero Ω) o
  obtain ⟨hdata,F,hconv,ha,hf,hno⟩ := limiting_obstruction_scale hd hn hJ Z.unit Z.scale
    hr.2 Z.small Z.leading Z.bound hme (fun h₁ h₂ => eff_scale_min hnn hm h₁ h₂) (eff_zero Ω)
    (eff_tendsto_zero hr.1 hnn ht) hi Z.delta Z.amplitude Z.modulus
    Z.solved Z.potential Z.localized Z.correction Z.logs Z.annulus Z.remainder
  obtain ⟨⟨τ,hτ,htop⟩,hhess⟩ := trace_hessian_diverge hd hn hJ hg Z.solved
    Z.smooth Z.scale Z.small Z.leading (hme.mono Ioc_subset_Icc_self)
    (fun _ h => eff_nonneg hnn (Ioc_subset_Icc_self h)) hi Z.nonzero Z.center
  have enlarge {u : M → ℝ} (h : IsDataModulus u (eff Ω) r₀) :=
    class_enlarge h hm hz ht (fun _ h' => eff_le hnn h')
  refine ⟨Z.U,Z.A,Z.b,τ,F,H,?_,hH,hconv,ha,enlarge hf,htop,hhess,hno⟩
  exact fun i => ⟨⟨Z.solved i,Z.smooth i,Z.smoothData i,(hdata i).1,enlarge (hdata i).2⟩,hτ i⟩

/-- The exact effective-modulus criterion, including the three
equivalences and the failure sequence, for general nondecreasing Ω. -/
theorem theorem_B_effective
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hz : Ω 0 = 0) (ht : Tendsto Ω (𝓝[>] 0) (𝓝 0)) :
    (DiniAt (eff Ω) r₀ 1 ↔ ∃ T : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) ∧
    (DiniAt (eff Ω) r₀ 1 ↔ ∃ H : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      hessianSup (E:=V) u ≤ H) ∧
    (DiniAt (eff Ω) r₀ 1 ↔ ∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) ∧
    (¬ DiniAt (eff Ω) r₀ 1 → ∀ o : M, SharpSequence n hw hχ K r₀ Ω o) := by

  have hn' : 0 < n := by omega
  have hnn : ∀ t ∈ Icc 0 r₀, 0 ≤ Ω t := fun _ h =>
    hz.symm.le.trans (hm (left_mem_Icc.mpr hr.1.le) h h.1)
  have bad := effective_sharp hd hn hJ hw hχ hg hK hr hm hz ht
  by_cases hi : DiniAt (eff Ω) r₀ 1
  · let σ := fun r => 2 * eff Ω r
    have sm : MonotoneOn σ (Icc 0 r₀) := fun _ ha _ hb h =>
      mul_le_mul_of_nonneg_left (eff_mono hnn hm ha hb h) (by norm_num)
    have sn : ∀ t ∈ Icc 0 r₀, 0 ≤ σ t :=
      fun _ h => mul_nonneg (by norm_num) (eff_nonneg hnn h)
    have si : DiniAt σ r₀ 1 := by
      refine dini_one.mpr (MeasureTheory.IntegrableOn.congr_fun
        ((dini_one.mp hi).const_mul 2) ?_ measurableSet_Ioc)
      intro t _
      simp [σ,mul_div_assoc]
    have red {F : M → ℝ} (h : IsDataModulus F Ω r₀) : IsDataModulus F σ r₀ :=
      (riemannian_reduction I₀ h hi).1
    obtain ⟨H,hH,hest⟩ := smooth_hessian_of_comparison hd hn' hJ hw hχ hg hr.1 si
      (smooth_comparison hd hn' hJ hw hχ hg K hr.1 sm sn si)
    obtain ⟨_,⟨C,_,htr⟩⟩ := PaperOne.theorem_1_3_prescribed_trace hd hn hJ hw hχ hg
    obtain ⟨⟨_,_,_,_,hsol⟩,_⟩ := theorem_A hd hn' hJ hw hχ hg hK.le hr.1 sm sn si
    refine ⟨⟨fun _ => ⟨C*(1+H),?_⟩,fun _ => hi⟩,⟨fun _ => ⟨H,?_⟩,fun _ => hi⟩,
      ⟨fun _ F ha hf => ?_,fun _ => hi⟩,bad⟩
    · intro u F b hs hu ha hf τ hτ x
      obtain ⟨ξ,⟨hξ,_,_,htop,hbound⟩,_⟩ :=
        htr H hH.le u F b hs hu (hest u F b (smooth_data hd hJ hs hu) ha (red hf) hu hs)
      have eq := (trace_exists hd hJ hw hχ u).unique hτ hξ
      rw [eq]
      exact (htop.2 (mem_range_self x)).trans hbound
    · intro u F b hs hu ha hf
      exact hest u F b (smooth_data hd hJ hs hu) ha (red hf) hu hs
    · obtain ⟨u,b,hs,_⟩ := hsol F ha (red hf)
      exact ⟨u,b,hs⟩
  · obtain ⟨o⟩ := (inferInstance : Nonempty M)
    obtain ⟨U,A,b,τ,F,_,ha,_,_,hk,hf,hu,hv,hno⟩ := bad hi o
    refine ⟨⟨fun h => (hi h).elim,?_⟩,⟨fun h => (hi h).elim,?_⟩,
      ⟨fun h => (hi h).elim,fun he => (hno (he F hk hf)).elim⟩,bad⟩
    · rintro ⟨T,hT⟩
      obtain ⟨i,hgt⟩ := (hu.eventually (eventually_gt_atTop T)).exists
      obtain ⟨⟨hs,hsm,_,hsize,hmod⟩,hτ⟩ := ha i
      exact (not_lt_of_ge (hT _ _ _ hs hsm hsize hmod _ hτ o) hgt).elim
    · rintro ⟨B,hB⟩
      obtain ⟨i,hgt⟩ := (hv.eventually (eventually_gt_atTop B)).exists
      obtain ⟨hs,hsm,_,hsize,hmod⟩ := (ha i).1
      exact (not_lt_of_ge (hB _ _ _ hs hsm hsize hmod) hgt).elim

end MAKH.AB
