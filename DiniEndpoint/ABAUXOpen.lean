module
public import DiniEndpoint.ABAUXLinear

/-! # Local solvability of the shifted complex Monge–Ampère equation -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology
open scoped Manifold ContDiff NNReal
namespace MAKH.AB.Auxiliary
open AH CTW Chart Intrinsic TwoPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {s : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M => TangentSpace 𝓘(ℝ,E) x] [ConnectedSpace M] in
private theorem interpolation (hd : Mollify.ChartDistance E M)
    (ι : X →L[ℝ] HSpace.space M (1/2))
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (HSpace.ev M (1/2) (ι x))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖ι x‖ ≤ ε * ‖x‖ + C * ‖HSpace.ev M (1/2) (ι x)‖ := by
  let S := (HSpace.ev M (1/2)).comp ι
  obtain ⟨L,hL⟩ := HSpace.include_c2 hd le_rfl S hu
  intro ε hε
  let δ := ε/(‖L‖+1)
  have hd₀ : 0 < δ := by unfold δ; positivity
  have hd₁ : ‖L‖ * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hε]
  refine ⟨1+2/δ,by positivity,fun x => ?_⟩
  let k : ℝ≥0 := ⟨ε * ‖x‖ + 2/δ * ‖S x‖,by positivity⟩
  have hH : HolderWith k (1/2) (S x) := by
    intro a b
    rw [edist_nndist,edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_rpow, ← dist_nndist, ← dist_nndist]
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,← Real.sqrt_eq_rpow]
    let d := Real.sqrt (dist a b)
    have hd' : 0 ≤ d := Real.sqrt_nonneg _
    by_cases h : d ≤ δ
    · have hl := (holderWith_one.mp (HSpace.holder (L x))).dist_le_mul a b
      rw [hL,coe_nnNorm] at hl
      refine hl.trans ?_
      rw [show dist a b = d^2 from (Real.sq_sqrt dist_nonneg).symm,Real.sqrt_sq hd',sq,← mul_assoc]
      change ‖L x‖ * d * d ≤ (k:ℝ) * d
      apply mul_le_mul_of_nonneg_right _ hd'
      refine (mul_le_mul (L.le_opNorm x) h hd' (by positivity)).trans ?_
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hd₁ (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · have h' : δ ≤ d := (not_le.mp h).le
      have hb := dist_le_norm_add_norm (S x a) (S x b)
      refine (hb.trans (add_le_add ((S x).norm_coe_le_norm a) ((S x).norm_coe_le_norm b))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h' k.coe_nonneg)
      change _ ≤ (ε * ‖x‖ + 2/δ * ‖S x‖)*δ
      rw [add_mul,mul_right_comm (2/δ),div_mul_cancel₀ _ hd₀.ne',two_mul]
      exact le_add_of_nonneg_left (by positivity)
  obtain ⟨z,hz,hb⟩ := HSpace.lift_holder (S x) hH
  have he : z = ι x := HSpace.injective hz
  rw [he] at hb
  change ‖ι x‖ ≤ ‖S x‖ + (ε * ‖x‖ + 2/δ * ‖S x‖) at hb
  change ‖ι x‖ ≤ ε * ‖x‖ + (1+2/δ) * ‖S x‖
  linarith only [hb]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem inverse_estimate (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hs : 0 < s)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (hev : Function.Injective ev)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hw (ev (ι x)) (ev y) → ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖)) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) →
      ∃ x, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) ∧ (L - s • ι) x = y ∧ ‖x‖ ≤ K*‖y‖ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨K,hK,h⟩ := hest
  obtain ⟨C,hC,hc'⟩ := hint (2*K*s)⁻¹ (by positivity)
  refine ⟨2*K*(1 + s*C)*(1 + ‖ev‖ / s), by positivity, fun y hy => ?_⟩
  obtain ⟨v,hv⟩ := solve_shift hd hJ hw hs (ev y) hy
  obtain ⟨x,hx⟩ := hinc v
  have hx' : (ev (ι x) : M → ℝ) = ⇑v := funext hx
  have he := (exists_unique_canonical hd hJ hw _).unique (hc x)
    (show Canonical n hw (ev (ι x)) (fun p => ev y p + s * v p) by rw [hx']; exact hv)
  have hxy : L x - s • ι x = y := by
    apply hev
    rw [map_sub,map_smul]
    ext q
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,congrFun he q,hx,smul_eq_mul,
      add_sub_cancel_right]
  have hxsm : ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) := by rw [hx']; exact v.contMDiff
  refine ⟨x,hxsm,hxy,?_⟩
  have ht := sup_shift hd hJ hw _ _ (hu x) (hc x) hs
  rw [← map_smul,← map_sub,hxy] at ht
  have hL : ‖L x‖ ≤ ‖L x - s • ι x‖ + s * ‖ι x‖ := by
    simpa only [sub_add_cancel, norm_smul, Real.norm_of_nonneg hs.le] using
      norm_add_le (L x - s • ι x) (s • ι x)
  have hι := mul_le_mul_of_nonneg_left (hc' x) (by positivity : 0 ≤ 2*K*s)
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2*K*s ≠ 0),one_mul] at hι
  have hb : ‖x‖ ≤ 2*K*(1 + s*C) * (‖L x - s • ι x‖ + ‖ev (ι x)‖) := by
    linarith only [h x _ hxsm (hc x),hι,mul_le_mul_of_nonneg_left hL hK.le,
      show 0 ≤ K*s*C*‖L x - s • ι x‖ by positivity]
  rw [hxy] at hb
  rw [mul_assoc _ (1 + ‖ev‖ / s),add_mul,one_mul,div_mul_eq_mul_div]
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (ht.trans (div_le_div_of_nonneg_right (ev.le_opNorm _) hs.le))) (by positivity))


private theorem local_open (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hs : 0 < s)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hW : MixedVolume n hw ev ι)
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hw (ev (ι x)) (ev y) → ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖)) :
    ∀ᶠ g in 𝓝 (0:Y), ContMDiff I₀ 𝓘(ℝ) ∞ (ev g) →
      ∃ z : X, ∀ p,
        realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
          (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
        Real.exp (ev g p + s * ev (ι z) p) •
          realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  obtain ⟨A,L,h₀,hdA,hc,hA⟩ := residual_of_mixed hd hJ hw ev ι hev he hmul hW 0
  have hi := inverse_estimate hd hJ hw hs ev ι L hev hu hinc hc hint hest
  let Q := fun y ↦ ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)
  let P := fun x ↦ Q (ι x)
  have hz : P 0 := by
    unfold P Q
    rw [map_zero,map_zero]
    exact contMDiff_const
  have hadd (x z : X) (hx : P x) (hz : P z) : P (x + z) := by
    unfold P Q
    rw [map_add,map_add]
    exact hx.add hz
  have hsub (y w : Y) (hy : Q y) (hw : Q w) : Q (y - w) := by
    unfold Q
    rw [map_sub]
    exact hy.sub hw
  let B := fun z ↦ A z - s • ι z
  have hB : ∀ᶠ x in 𝓝 (0:X), P x → Q (B x) := by
    filter_upwards [hA] with x hx
    intro hp
    refine hsub _ _ (log_residual_smooth hd hJ hw hp 0 hx) ?_
    unfold Q
    rw [map_smul]
    exact (contMDiff_const (c:=s)).mul hp
  have hd' : HasStrictFDerivAt A L 0 := by
    have hm : (0 : X →L[ℝ] ℝ).smulRight (1:Y) = 0 := by ext; simp
    rwa [hm,sub_zero] at hdA
  have hB' : HasStrictFDerivAt B (L - s • ι) 0 := hd'.sub (s • ι).hasStrictFDerivAt
  have ho := open_on_class P Q hz hadd hsub B _ (by simp [B,h₀]) hB' hB hi hA
  filter_upwards [ho] with g hg
  intro h
  obtain ⟨z,hz,rfl⟩ := hg h
  refine ⟨z,fun p => ?_⟩
  have hzz := hz p
  simpa only [B,map_sub,map_smul,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,sub_add_cancel,zero_apply,add_zero] using hzz

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- In the actual finite-atlas spaces, every sufficiently small smooth
multiple of a given function lies in the range of the shifted residual. -/
theorem relative_open (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hs : 0 < s)
    (F : M → ℝ) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ z : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 z ∧ ∀ p,
      realWedge (potentialForm z (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (r * F p + s * z p) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨a,r,_,hK⟩ := exists_coordinateCover (E := E) (M := M)
  have ha : 0 < (1/2 : ℝ≥0) := by norm_num
  have ha' : (1/2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨X,_,_,_,S,_,hu,hinc,hH,hN⟩ := Jets.exists_space hK ha ha'.le
  have hcover (p : M) : ∃ U ∈ 𝓝 (chartAt E p p), ∀ x : X, ∃ C,
      HolderOnWith C (1/2) (fderiv ℝ (fderiv ℝ (localPotential E (S x) p))) U := by
    obtain ⟨U,hU,h⟩ := holder_chart hK ha ha' p
    exact ⟨U,hU,fun x => h (S x) (hu x) (hH x)⟩
  have hd' := Mollify.riemannian_chart_distance (E:=E) (M:=M)
  obtain ⟨ι,hι⟩ := HSpace.include_c2 hd' ha'.le S hu
  let ev := HSpace.ev M (1/2)
  have hu' : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι x)) := by simpa only [ev,hι] using hu
  have hinc' : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p :=
    by simpa only [ev,hι] using hinc
  have hW := mixed_of_partials hd hJ hw ev ι HSpace.one HSpace.mul hu' hinc'
    (by simpa only [ev,hι] using HSpace.partials hd' ha ha'.le S hu hcover)
  obtain ⟨K,hK',h⟩ := linear_from_charts hw hK S hN (TraceSchauder.canonical hd hJ hw hn ha ha')
  have hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hw (ev (ι x)) (ev y) → ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖) := by
    refine ⟨K*2,by positivity,?_⟩
    intro x y hx hc
    simp only [ev,hι] at hx hc ⊢
    have hy : ‖HSpace.ev M (1/2) y‖ ≤ ‖y‖ := norm_fst_le y.val
    have hb := h x _ _ hx (HSpace.holder y) hc
    refine hb.trans ?_
    rw [mul_assoc,coe_nnNorm]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (S x)]) hK'.le
  have ho := local_open hd hJ hw hs ev ι HSpace.injective HSpace.one HSpace.mul hu'
    hinc' hW (interpolation hd' ι hu') hest
  obtain ⟨x,hx⟩ := hinc' ⟨F,hF⟩
  have hlim : Tendsto (fun t : ℝ ↦ t • ι x) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).smul_const (ι x))
  filter_upwards [hlim.eventually ho] with t ht
  have heq : (ev (t • ι x) : M → ℝ) = fun p ↦ t*F p := by
    funext p
    rw [map_smul,ContinuousMap.smul_apply,hx]
    rfl
  have hsm : ContMDiff I₀ 𝓘(ℝ) ∞ (ev (t • ι x)) := by
    rw [heq]
    exact (contMDiff_const (c := t)).mul hF
  obtain ⟨z,hz⟩ := ht hsm
  exact ⟨_,hu' z,fun p => by simpa only [congrFun heq p] using hz p⟩

end MAKH.AB.Auxiliary
