module

public import MAKH.CTWSmoothCanon
public import MAKH.TraceConverseNorm

@[expose] public section

/-!
# Regularity of the actual trace density

A single nonzero evaluation of the reference top form suffices near a
chart centre. Its sign may be negative. The real logarithm of the signed
evaluation is smooth away from zero, and its derivative recovers the
variation because changing the reference adds a constant in time.
-/

noncomputable section

open Bundle Module Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.TwoPoint

open MAKH.Intrinsic MAKH.CTW MAKH.Strong MAKH.Chart MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

set_option maxHeartbeats 1200000 in
/-- Smooth first variation of a line of real two-forms in a fixed chart.
Only one nonvanishing top form at the base point is needed. -/
theorem logVariation_smooth_at {S : Set E} (hS : IsOpen S) {z : E} (hz : z ∈ S)
    (A B : E → Tensor E) (ha : ∀ x u v, A x u v = -A x v u)
    (hb : ∀ x u v, B x u v = -B x v u)
    (hA : ∀ x ∈ S, ∀ u v, ContDiffAt ℝ ∞ (fun y => A y u v) x)
    (hB : ∀ x ∈ S, ∀ u v, ContDiffAt ℝ ∞ (fun y => B y u v) x)
    (hne : realWedge (A z) (ha z) ^ n ≠ 0) {f : E → ℝ}
    (hf : ∀ x ∈ S, LogVariation n (A x) (B x) (ha x) (hb x) (f x)) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨v,hn⟩ : ∃ v : Fin (2*n) → E,
      wedgeEval v (realWedge (A z) (ha z) ^ n) ≠ 0 := by
    by_contra! hall
    exact hne (wedgeEval_ext (wedge_two_pow_mem (asRealWedge_mem _ _) n)
      (Submodule.zero_mem _) (fun v => by rw [map_zero]; exact hall v))
  let D := fun x => wedgeEval v (realWedge (A x) (ha x) ^ n)
  let P := fun y : ℝ × E => A y.2 + y.1 • B y.2
  have hp (y : ℝ × E) := line_skew (ha y.2) (hb y.2) y.1
  let N := fun y : ℝ × E => wedgeEval v (realWedge (P y) (hp y) ^ n)
  let G := fun y => Real.log (N y)
  have hD : ContDiffAt ℝ ∞ D z := contDiffAt_wedge_power A ha (hA z hz) n (wedgeEval v)
  have hG (x : E) (hx : x ∈ S) (hd : D x ≠ 0) :
      ContDiffAt ℝ ∞ G (0,x) ∧ HasDerivAt (fun t => G (t,x)) (f x) 0 := by
    obtain ⟨q,hq,hq'⟩ := hf x hx
    have he : ∀ᶠ t in 𝓝 (0:ℝ), N (t,x) = Real.exp (q t) * D x := by
      filter_upwards [hq'] with t ht
      change wedgeEval v (realWedge (A x+t • B x) (line_skew (ha x) (hb x) t) ^ n) = _
      rw [ht,map_smul,smul_eq_mul]
    have hN : ContDiffAt ℝ ∞ N (0,x) := by
      refine contDiffAt_wedge_power P hp ?_ n (wedgeEval v)
      intro u w
      have hs : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (0,x) := contDiffAt_snd
      have h₁ := (hA x hx u w).comp (0,x) hs
      have h₂ := (hB x hx u w).comp (0,x) hs
      exact h₁.add (contDiffAt_fst.mul h₂)
    refine ⟨hN.log (he.self_of_nhds.trans_ne (mul_ne_zero (Real.exp_pos _).ne' hd)),?_⟩
    apply (hq.add_const (Real.log (D x))).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    change Real.log (N (t,x)) = q t + Real.log (D x)
    rw [ht,Real.log_mul (Real.exp_pos _).ne' hd,Real.log_exp]
  have hs : ContDiffAt ℝ ∞ (fun y => ((0:ℝ),y)) z := contDiffAt_const.prodMk contDiffAt_id
  have ht := ((hG z hz hn).1.fderiv_right (m := ∞) (by simp)).comp z hs
  apply (ht.clm_apply (contDiffAt_const (c := ((1:ℝ),(0:E))))).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds hz,hD.continuousAt.eventually_ne hn] with x hx hd
  have hγ : HasDerivAt (fun t => (t,x)) (1,0) (0:ℝ) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h := hG x hx hd
  have hg := (h.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  exact h.2.unique hg

variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

/-- The trace of the first background form with respect to the second
is smooth without choosing a smoothly varying adapted basis. -/
theorem smooth_background_trace (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) {f : M → ℝ}
    (hf : ∀ p, LogVariation n (atCenter χ p) (atCenter ωg p)
      (center_skew hχ p) (center_skew hw p) (f p)) :
    ContMDiff I₀ 𝓘(ℝ) ∞ f := by
  intro p
  let c := extChartAt I₀ p
  let z := c p
  have hz : z ∈ c.target := mem_extChartAt_target p
  have ho : IsOpen c.target := by simpa [c,mfld_simps] using (chartAt E p).open_target
  have hne := realWedge_power_ne_zero hd _ (frame_square hj p hz) _ (form_skew hχ p z)
    (form_type hχ p hz) (inFrameForm_positive hχ p hz)
  rw [contMDiffAt_iff_source, show range I₀ = univ by simp, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  have hsm {A : TwoField E M} (ha : IsPositiveForm J A) (x) (hx : x ∈ c.target) (u w : E) :=
    ((ho.contDiffOn_iff.mp (ha.1 p) hx).clm_apply (contDiffAt_const (c := u))).clm_apply
      (contDiffAt_const (c := w))
  refine logVariation_smooth_at ho hz (inFrameForm χ p) (inFrameForm ωg p)
    (form_skew hχ p) (form_skew hw p) (hsm hχ) (hsm hw) hne ?_
  intro x hx
  let q := c.symm x
  have hq := mem_chart_source E q
  obtain ⟨g,hg,he⟩ := hf q
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with t ht
  refine realWedge_pull_smul _ _ _ _ _ _ _ _ (fderiv ℝ (changeChart E p q) x)
    ?_ (change_form p q hx hq χ) ht
  intro X Y
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [change_form p q hx hq χ,change_form p q hx hq ωg]
  rfl

/-- Separate the smooth background trace from the canonical operator
on the potential by a pointwise computation in one χ-unitary basis. -/
theorem trace_sub_canonical (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ f : M → ℝ}
    (ht : TraceDensity n hw hχ φ τ) (hf : Canonical n hχ φ f) (x : M) :
    LogVariation n (atCenter χ x) (atCenter ωg x)
      (center_skew hχ x) (center_skew hw x) ((τ - f) x) := by
  have hJ := frame_square hj x (mem_extChartAt_target x)
  let j := inFrame J x (chartAt E x x)
  obtain ⟨T,hT⟩ := exists_metric_frame j hJ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ T)
    (frameJ_orthogonal j hJ _ (center_skew hχ x) T hT) hd
  have ht' := (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
    (potentialForm_type φ _ _ x hJ (center_type hw x)) T hT e he _).mp (ht x)
  have hf' := (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) _ (direction_type _ hJ) T hT e he _).mp (hf x)
  apply (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) _ (center_type hw x) T hT e he _).mpr
  rw [Pi.sub_apply,ht',hf',← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [potentialForm_apply,direction_apply,add_sub_cancel_right]

/-- A smooth potential has a smooth trace density in the almost
Hermitian geometry, independently of the equation. -/
theorem trace_smooth (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ : M → ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (ht : TraceDensity n hw hχ φ τ) :
    ContMDiff I₀ 𝓘(ℝ) ∞ τ := by
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hj hχ φ).exists
  have hb := smooth_background_trace hd hj hw hχ (trace_sub_canonical hd hj ht hf)
  have hc := canonical_smooth hd hj hφ hf
  simpa only [sub_add_cancel] using hb.add hc

/-- In particular the supremum in the statement of Lemma 4.1 is reached
by the actual trace and is not a default value for an unbounded set. -/
theorem trace_sup_attained [CompactSpace M] [Nonempty M]
    (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {φ τ : M → ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (ht : TraceDensity n hw hχ φ τ) :
    IsGreatest (range τ) (⨆ x, τ x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (trace_smooth hd hj hφ ht).continuous.continuousOn
  have hmax : IsGreatest (range τ) (τ x) :=
    ⟨mem_range_self _,by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩
  rw [iSup,hmax.csSup_eq]
  exact hmax

variable [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- MA Lemma 4.1, converse, for the full family of smooth solutions.
The common bound H can be any upper bound for the intrinsic operator
norm. The geometric constant is selected independently of H and F. -/
theorem lemma_4_1_converse
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H → ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → hessianSup (E:=E) φ ≤ H →
      ∃! τ, TraceDensity n hw hχ φ τ ∧ ContMDiff I₀ 𝓘(ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
        IsGreatest (range τ) (⨆ x, τ x) ∧ (⨆ x, τ x) ≤ C*(1+H) := by
  obtain ⟨C,hC,hc⟩ := trace_converse_sup hd hJ hw hχ hm
  refine ⟨C,hC,?_⟩
  intro H _ φ F b hs hu hH
  obtain ⟨τ,⟨ht,hn,hb⟩,_⟩ := hc φ F b hs hu
  refine ⟨τ,⟨ht,trace_smooth hd hJ hu ht,hn,trace_sup_attained hd hJ hu ht,?_⟩,
    fun _ h => (trace_exists hd hJ hw hχ φ).unique h.1 ht⟩
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hH _) hC.le)

end MAKH.TwoPoint
