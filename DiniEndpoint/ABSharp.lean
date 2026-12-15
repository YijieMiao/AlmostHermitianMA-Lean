module

public import MAKH.AlmostUnique
public import MAKH.JetTaylor
public import MAKH.Modulus

@[expose] public section

/-! The limiting-datum obstruction for Theorem B. Only the upper contact
is needed at the puncture, so no connectedness of a punctured manifold
has to be postulated. -/

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian MAKH.Strong

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 120000

section Direction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centered second difference in a single chart direction. -/
def second (f : E → ℝ) (x w : E) (t : ℝ) : ℝ :=
  (f (x + t • w) + f (x - t • w) - 2 * f x) / t^2

/-- A local C² competitor has locally bounded second differences.
Only germ regularity at the center is needed. -/
theorem second_upper {f : E → ℝ} {x w : E}
    (hf : ContDiffAt ℝ 2 f x) (hw : ‖w‖ = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), second f x w t ≤ Jet.d2 f x w w + 8 := by
  have hc : ContinuousAt (Jet.d2 f) x :=
    ((hf.fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) le_rfl).continuousAt
  obtain ⟨δ₁,hδ₁,h₁⟩ := (Metric.continuousAt_iff (f:=Jet.d2 f) (a:=x)).mp hc 1 one_pos
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have h {y : E} (hy : dist y x < δ) : ContDiffAt ℝ 2 f y ∧ ‖Jet.d2 f y - Jet.d2 f x‖ ≤ 1 := by
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hy
    exact ⟨h₂ h₄,(dist_eq_norm (Jet.d2 f y) (Jet.d2 f x)).symm.le.trans (h₁ h₃).le⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht
  have ht' := ht.1
  have hh (y : E) (hy : y ∈ ball x (2*t)) : dist y x < δ := by
    linarith [mem_ball.mp hy,ht.2]
  have hb := Jet.taylor_error (u:=f) (x:=x) (s:=2*t) (ε:=1) (by positivity) one_pos.le
    (fun y hy => (h (hh y hy)).1) (fun y hy => (h (hh y hy)).2)
  have htw : ‖t • w‖ < 2*t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht',hw,mul_one]
    linarith
  have h₁ := abs_le.mp (hb (x+t • w) (by simpa [mem_ball,dist_eq_norm] using htw))
  have h₂ := abs_le.mp (hb (x-t • w) (by simpa [mem_ball,dist_eq_norm] using htw))
  have h₃ := Jet.poly_centered x (f x) (fderiv ℝ f x) (Jet.d2 f x) x w t
  rw [show Jet.poly x (f x) (fderiv ℝ f x) (Jet.d2 f x) x = f x by simp [Jet.poly]] at h₃
  exact (div_le_iff₀ (show 0 < t^2 by positivity)).mpr (by linarith only [h₁.2,h₂.2,h₃])

/-- A divergent positive second difference rules out a smooth upper
support, even if it is translated by an arbitrary constant. -/
theorem no_upper {f v : E → ℝ} {x w : E} {t : ℕ → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (hw : ‖w‖ = 1)
    (ht : Tendsto t atTop (𝓝[>] 0))
    (hdiv : Tendsto (fun j => second f x w (t j)) atTop atTop)
    (hmax : ∀ y, f y - v y ≤ f x - v x) : False := by
  obtain ⟨j,hj,hg⟩ := ((ht.eventually (second_upper hv hw)).and
    (hdiv.eventually (eventually_gt_atTop (Jet.d2 v x w w + 8)))).exists
  have hle : second f x w (t j) ≤ second v x w (t j) :=
    div_le_div_of_nonneg_right
      (by linarith only [hmax (x + t j • w),hmax (x - t j • w)]) (sq_nonneg _)
  exact hg.not_ge (hle.trans hj)

end Direction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {v u F G : M → ℝ} {b c : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

/-- Control of the normalizing constant by the log density. -/
theorem constant_bound [CompactSpace M] [Nonempty M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ u F b) (hv : solution n hw hχ v G c)
    {ε : ℝ} (he : ∀ x, |F x - G x| ≤ ε) : |b-c| ≤ ε := by
  obtain ⟨_,_,_,_,h⟩ := common_frames hd hJ hw hχ
  obtain ⟨_,hA⟩ := h u F b hu
  obtain ⟨_,hB⟩ := h v G c hv
  obtain ⟨x,_,_,hx⟩ := density_comparison (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) hA hB
  obtain ⟨y,_,_,hy⟩ := density_comparison (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) hB hA
  exact abs_le.mpr ⟨by linarith only [hy,(abs_le.mp (he y)).2],
    by linarith only [hx,(abs_le.mp (he x)).1]⟩

/-- The strong maximum principle for two classical pairs applies locally
where the two data agree. No equality of the data elsewhere is used. -/
theorem max_local (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ u F b) (hv : solution n hw hχ v G b)
    (p : M) (hFG : F =ᶠ[𝓝 p] G) (hm : IsLocalMax (u-v) p) :
    ∀ᶠ q in 𝓝 p, u q - v q = u p - v p := by
  let a := chartAt E p p
  let U := (extChartAt I₀ p).target
  have ha : a ∈ U := mem_extChartAt_target p
  have hU : IsOpen U := by simpa [U,mfld_simps] using (chartAt E p).open_target
  have ht : Tendsto (chartAt E p).symm (𝓝 a) (𝓝 p) := by
    simpa [a,(chartAt E p).left_inv (mem_chart_source E p)] using
      ((chartAt E p).continuousAt_symm ((chartAt E p).map_source (mem_chart_source E p))).tendsto
  have he : ∀ᶠ z in 𝓝 a, z ∈ U ∧ F ((chartAt E p).symm z) = G ((chartAt E p).symm z) ∧
      (u-v) ((chartAt E p).symm z) ≤ (u-v) p :=
    by
      filter_upwards [hU.mem_nhds ha,ht.eventually hFG,ht.eventually (show ∀ᶠ q in 𝓝 p, (u-v) q ≤ (u-v) p from hm)] with z hz e m
      exact ⟨hz,e,m⟩
  obtain ⟨s,hs,hos,has⟩ := _root_.mem_nhds_iff.mp he
  have hsub : s ⊆ U := fun _ hz => (hs hz).1
  have hvol : EqualVolumeOn n s (inFrame J p) (inFrameForm ωg p)
      (localPotential E u p) (localPotential E v p) := by
    obtain ⟨hj,hω,hsu,_,hsq,htp,hpos,_,_,_⟩ := chart_comparison hJ hu hu p
    obtain ⟨_,_,hsv,_,_,_,hpos',_,_,_⟩ := chart_comparison hJ hv hv p
    refine ⟨hj.mono hsub,hω.mono hsub,hsu.mono hsub,hsv.mono hsub,
      fun z hz => hsq z (hsub hz),fun z hz => htp z (hsub hz),
      fun z hz => hpos z (hsub hz),fun z hz => hpos' z (hsub hz),
      fun z _ => form_skew hw p z,fun z hz => ?_⟩
    have eh : F ((extChartAt I₀ p).symm z) = G ((extChartAt I₀ p).symm z) := (hs hz).2.1
    have h1 := local_equation hJ hu p (hsub hz)
    rw [eh] at h1
    exact h1.trans (local_equation hJ hv p (hsub hz)).symm
  obtain ⟨t,l,L,B,hot,hat,hc,hl,hop⟩ := local_comparison hd hos hvol has
  have hx : (localPotential E u p - localPotential E v p) a = u p - v p := by
    simp [a,localPotential,(chartAt E p).left_inv (mem_chart_source E p)]
  have hmax : ∀ z ∈ t ∩ s, (localPotential E u p - localPotential E v p) z ≤
      (localPotential E u p - localPotential E v p) a := by
    intro z hz
    rw [hx]
    exact (hs hz.2).2.2
  have hn := maximum_neighborhood (hot.inter hos) (hc.mono inter_subset_left) hl
    (fun z hz => hop z hz.1) ⟨hat,has⟩ hmax
  have hf := ((chartAt E p).continuousAt (mem_chart_source E p)).tendsto
  filter_upwards [hf.eventually hn,(chartAt E p).open_source.mem_nhds (mem_chart_source E p)]
    with q hq hsrc
  simpa [localPotential,(chartAt E p).left_inv hsrc] using hq.2.trans hx


variable [CompactSpace M] [ConnectedSpace M]

/-- Stability of the normalizing constant along a family with constant b.
This works without a uniform second derivative bound. -/
theorem limit_constant (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {U A : ℕ → M → ℝ} (hseq : ∀ j, solution n hw hχ (U j) (A j) b)
    (hlim : TendstoUniformly A F atTop) (hv : solution n hw hχ v F c) : c = b := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformly_iff.mp hlim (|c-b|/2) (half_pos hp)).exists
  have hbound : |c-b| ≤ |c-b|/2 := constant_bound hd hJ hv (hseq j)
    (fun x => by simpa only [Real.dist_eq] using (hj x).le)
  exact (half_lt_self hp).not_ge hbound

/-- If the approximating pairs stabilize locally up to translations
outside one point, a competing classical pair forces the limiting
difference to attain its maximum at that point. -/
theorem max_at_puncture (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {U A : ℕ → M → ℝ} (hseq : ∀ j, solution n hw hχ (U j) (A j) b)
    (hu : Continuous u) (hv : solution n hw hχ v F b) {o : M}
    (hlocal : ∀ p, p ≠ o → ∃ (j : ℕ) (r : ℝ), ∀ᶠ q in 𝓝 p,
      u q = U j q + r ∧ A j q = F q) :
    ∀ q, u q - v q ≤ u o - v o := by
  let f := u-v
  have hf : Continuous f := hu.sub hv.1.continuous
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  have hmax (q : M) : f q ≤ f x := hm (mem_univ q)
  suffices h : f o = f x from fun q => (hmax q).trans_eq h.symm
  by_contra ho
  let S := {q | f q = f x}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change f p = f x at hp
    have hne : p ≠ o := fun eq => ho (eq ▸ hp)
    obtain ⟨j,r,hj⟩ := hlocal p hne
    have he : u p = U j p + r := hj.self_of_nhds.1
    have hl : IsLocalMax (U j-v) p := by
      change ∀ᶠ q in 𝓝 p, U j q - v q ≤ U j p - v p
      filter_upwards [hj] with q hq
      have hqp : u q - v q ≤ u p - v p := (hmax q).trans_eq hp.symm
      linarith only [he,hq.1,hqp]
    have hfg : A j =ᶠ[𝓝 p] F := hj.mono fun _ hq => hq.2
    filter_upwards [hj,max_local hd hJ (hseq j) hv p hfg hl] with q hq hqq
    change f q = f x
    apply Eq.trans _ hp
    change u q - v q = u p - v p
    linarith only [hq.1,he,hqq]
  have hcl : IsClopen S := ⟨isClosed_eq hf continuous_const,hs⟩
  exact ho (show o ∈ S from (hcl.eq_univ ⟨x,rfl⟩).symm ▸ mem_univ o)

/-- An obstruction to *any* classical solution of the limiting equation,
including solutions with a different normalizing constant.
The input consists of the approximating solutions, convergence, local
stabilization, and divergence of one second difference relative to U 0. -/
theorem no_classical_of_sequence (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {U A : ℕ → M → ℝ} (hseq : ∀ j, solution n hw hχ (U j) (A j) b)
    (hu : TendstoUniformly U u atTop) (hf : TendstoUniformly A F atTop) {o : M}
    (hlocal : ∀ p, p ≠ o → ∃ (j : ℕ) (r : ℝ), ∀ᶠ q in 𝓝 p,
      u q = U j q + r ∧ A j q = F q)
    {w : E} (hw' : ‖w‖ = 1) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (hdiv : Tendsto (fun j => second (localPotential E (u - U 0) o)
      (chartAt E o o) w (t j)) atTop atTop) :
    ¬ ∃ v c, solution n hw hχ v F c := by
  rintro ⟨v,c,hv⟩
  have he := limit_constant hd hJ hseq hf hv
  subst c
  have hc := hu.continuous (Eventually.of_forall fun j => (hseq j).1.continuous).frequently
  have hmax := max_at_puncture hd hJ hseq hc hv hlocal
  obtain ⟨_,_,_,_,h⟩ := common_frames hd hJ hw hχ
  obtain ⟨_,_,h₀,_⟩ := h _ _ _ (hseq 0)
  obtain ⟨_,_,h₁,_⟩ := h _ _ _ hv
  have htest : ContDiffAt ℝ 2 (localPotential E (v - U 0) o) (chartAt E o o) :=
    (h₁ o).sub (h₀ o)
  apply no_upper htest hw' ht hdiv
  intro y
  simp only [localPotential,Function.comp_apply,Pi.sub_apply,
    (chartAt E o).left_inv (mem_chart_source E o)]
  linarith only [hmax ((chartAt E o).symm y)]

end MAKH.ABSharp
