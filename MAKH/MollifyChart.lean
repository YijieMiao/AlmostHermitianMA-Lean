module

public import MAKH.MollifyKernel
public import MAKH.Modulus
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

/-! Local coordinate estimates for mollification, MA §4.2. -/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace MAKH.Mollify

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]

/-- Continuity follows even for a monotone majorant with jumps. -/
theorem uniform_of_modulus {F : M → ℝ} {Ω : ℝ → ℝ} {R : ℝ} (hm : IsDataModulus F Ω R) :
    UniformContinuous F := by
  obtain ⟨hR,_,_,_,_,hlim,h⟩ := hm
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨d,hd,he⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨min d R, lt_min hd hR, fun {x y} hxy => ?_⟩
  rcases eq_or_ne x y with rfl|hn
  · simpa using hε
  have htt := he (show dist x y ∈ Ioi 0 from dist_pos.mpr hn)
    (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using (lt_min_iff.mp hxy).1)
  rw [Real.dist_eq, sub_zero] at htt
  rw [Real.dist_eq]
  exact (h x y (lt_min_iff.mp hxy).2.le).trans_lt ((le_abs_self _).trans_lt htt)

variable [ChartedSpace E M]

/-- The geometric metric assumption. Around each center the designated
chart and its inverse are Lipschitz for pairs of nearby points.
The constants and the neighborhoods may vary with the center. -/
def ChartDistance (E M : Type*) [NormedAddCommGroup E] [MetricSpace M]
    [ChartedSpace E M] : Prop :=
  ∀ x : M, ∃ (K : ℝ), 1 ≤ K ∧
    (∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
       dist (chartAt E x y) (chartAt E x z) ≤ K * dist y z) ∧
    (∃ V ∈ 𝓝 (chartAt E x x), ∀ y ∈ V, ∀ z ∈ V,
       dist ((chartAt E x).symm y) ((chartAt E x).symm z) ≤ K * dist y z)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The global Lipschitz constant of each smooth partition function
can be deduced from the chart comparison and compactness. -/
theorem smooth_lipschitz [CompactSpace M] (hd : ChartDistance E M)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * dist x y := by
  have hl : LocallyLipschitz f := by
    intro x
    obtain ⟨K,hK,⟨U,hU,hfor⟩,_⟩ := hd x
    let c := chartAt E x
    have hcx : x ∈ c.source := mem_chart_source E x
    have hci : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c x) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := x)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hcx))
    have hf' : ContDiffAt ℝ 1 (f ∘ c.symm) (c x) :=
      (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp _ hci)).of_le (by simp)
    obtain ⟨A,V,hV,hA⟩ := hf'.exists_lipschitzOnWith
    have hc : ContinuousAt c x := c.continuousAt hcx
    refine ⟨⟨A*K, mul_nonneg A.coe_nonneg (by linarith)⟩, U ∩ c.source ∩ c ⁻¹' V,
      inter_mem (inter_mem hU (c.open_source.mem_nhds hcx)) (hc.preimage_mem_nhds hV), ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    rintro y ⟨⟨hy,hy'⟩,hyv⟩ z ⟨⟨hz,hz'⟩,hzv⟩
    have h := hA.dist_le_mul (c y) hyv (c z) hzv
    simp only [Function.comp_apply, c.left_inv hy', c.left_inv hz'] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hfor y hy z hz) A.coe_nonneg).trans_eq
      (mul_assoc _ _ _).symm)
  obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hl.locallyLipschitzOn
  refine ⟨A, A.coe_nonneg, fun x y => ?_⟩
  rw [← Real.dist_eq]
  exact hA.dist_le_mul x (mem_univ _) y (mem_univ _)

variable [FiniteDimensional ℝ E]

/-- A geometric neighborhood and its constant are chosen before the data
or precision. Tietze extension on a closed coordinate ball does not affect
any sample taken by the convolution on the smaller neighborhood. -/
theorem local_smoothing (hd : ChartDistance E M) (x : M) :
    ∃ (W : Set M) (D : ℝ), IsOpen W ∧ x ∈ W ∧ 1 ≤ D ∧
      ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R A ε : ℝ), IsDataModulus F Ω R →
      (∀ y, |F y| ≤ A) → 0 < ε →
      ∃ g : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ g W ∧
        (∀ y ∈ W, |g y| ≤ A ∧ |g y - F y| ≤ ε) ∧
        ∀ y ∈ W, ∀ z ∈ W, D * dist y z ≤ R → |g y - g z| ≤ Ω (D * dist y z) := by
  obtain ⟨K,hK,⟨U,hU,hfor⟩,⟨V,hV,hback⟩⟩ := hd x
  let c := chartAt E x
  have hcx : x ∈ c.source := mem_chart_source E x
  have hc : ContinuousAt c x := c.continuousAt hcx
  have hn := inter_mem hV (c.open_target.mem_nhds (c.map_source hcx))
  obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  obtain ⟨W,hws,hwo,hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem hU (c.open_source.mem_nhds hcx))
      (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))))
  let T := closedBall (c x) r
  have hkt : 0 < K := by linarith
  refine ⟨W,K*K,hwo,hx,one_le_mul_of_one_le_of_one_le hK hK,?_⟩
  intro F Ω R A ε hm ha he
  have hF := uniform_of_modulus hm
  have ht : ContinuousOn (F ∘ c.symm) T :=
    hF.continuous.comp_continuousOn (c.continuousOn_symm.mono fun _ hu => (hrV hu).2)
  let f : C(T, ℝ) := ⟨_, ht.domRestrict⟩
  have htc : IsClosed T := isClosed_closedBall
  obtain ⟨f',hf'⟩ := f.exists_extension htc.isClosedEmbedding_subtypeVal
  have hEq (v : E) (hv : v ∈ T) : f' v = F (c.symm v) :=
    DFunLike.congr_fun hf' (⟨v,hv⟩ : T)
  obtain ⟨s,hs,hε⟩ := Metric.uniformContinuous_iff.mp hF ε he
  let δ := min (r/2) (s/K)
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  obtain ⟨g,hg,hpoint,hpair⟩ := smooth_average f'.continuous hδ
  have hsamp (y : M) (hy : y ∈ W) (u : E) (hu : ‖u‖ < δ) : c y - u ∈ T := by
    have hv : dist (c y) (c x) < r/2 := (hws hy).2
    exact mem_closedBall.mpr ((dist_triangle (c y - u) (c y) (c x)).trans
      (by rw [dist_eq_norm_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
          linarith [(lt_min_iff.mp hu).1]))
  refine ⟨g ∘ c, ?_, ?_, ?_⟩
  · have hcg := contMDiff_iff_contDiff.mpr hg
    exact hcg.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := x)).mono fun _ hy => (hws hy).1.2)
  · intro y hy
    refine ⟨?_,hpoint (c y) (F y) ε ?_⟩
    · simpa only [sub_zero, Function.comp_apply] using hpoint (c y) 0 A (fun u hu => by
        rw [hEq _ (hsamp y hy u hu), sub_zero]
        exact ha _)
    intro u hu
    have hu' := hsamp y hy u hu
    rw [hEq _ hu', ← Real.dist_eq]
    apply le_of_lt
    apply hε
    have hcy : c y ∈ T := ball_subset_closedBall
      ((ball_subset_ball (half_lt_self hr).le) (hws hy).2)
    have hb := hback _ (hrV hu').1 _ (hrV hcy).1
    change dist (c.symm (c y - u)) (c.symm (c y)) ≤ K * dist (c y - u) (c y) at hb
    rw [c.left_inv (hws hy).1.2, dist_eq_norm_sub, sub_right_comm, sub_self, zero_sub, norm_neg] at hb
    exact hb.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hkt).mp (lt_min_iff.mp hu).2)
  intro y hy z hz hR
  apply hpair
  intro u hu
  have hy' := hsamp y hy u hu
  have hz' := hsamp z hz u hu
  rw [hEq _ hy', hEq _ hz']
  have hle : dist (c.symm (c y - u)) (c.symm (c z - u)) ≤ K*K * dist y z := by
    apply (hback _ (hrV hy').1 _ (hrV hz').1).trans
    rw [dist_sub_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfor _ (hws hy).1.1 _ (hws hz).1.1) hkt.le
  exact (hm.2.2.2.2.2.2 _ _ (hle.trans hR)).trans
    (hm.2.2.2.1 ⟨dist_nonneg,hle.trans hR⟩ ⟨dist_nonneg.trans hle,hR⟩ hle)

end MAKH.Mollify
