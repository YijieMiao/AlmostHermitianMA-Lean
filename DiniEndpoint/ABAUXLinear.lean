module
public import MAKH.CTWRealSolve
public import MAKH.CTWExist

/-!
# Resolvent of the linearized log volume at every positive shift

The coercive shift is removed by the compact inclusion of H¹ into L².
Regularity and the maximum principle rule out a kernel at the desired
shift. This uses the actual metric of the positive linearization form.
-/
@[expose] public section
noncomputable section
open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.AB.Auxiliary
open SobolevH1 AH CTW

private theorem fredholm {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (a b : H →L[ℝ] K) (s : ℝ) (ha : IsCompactOperator a)
    (h0 : ∀ u, (∀ v, shiftForm a b s u v = 0) → u = 0) (f : K) :
    ∃ u, ∀ v, shiftForm a b s u v = ⟪f,a v⟫_ℝ := by
  let r := 1 + ‖b‖^2
  let Q : K →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (.id ℝ K) a
  let P := (s-r) • (Q.comp a)
  have hp : IsCompactOperator P := (ha.clm_comp Q).smul (s-r)
  have heq : shiftForm a b s - P = shiftForm a b r := by
    ext u v
    change shiftForm a b s u v - (s-r) * ⟪a u,a v⟫_ℝ = _
    rw [shiftForm_apply,shiftForm_apply]
    ring
  have hr : Function.Bijective (shiftForm a b s - P : H →L[ℝ] H →L[ℝ] ℝ) := by
    rw [heq]
    constructor
    · intro u w h
      exact (weak_shift a b (s:=r) le_rfl (shiftForm a b r w)).unique
        (fun v => DFunLike.congr_fun h v) (fun _ => rfl)
    · intro ℓ
      obtain ⟨u,hu⟩ := (weak_shift a b (s:=r) le_rfl ℓ).exists
      exact ⟨u,ContinuousLinearMap.ext hu⟩
  obtain ⟨U,hU⟩ := compact_correction (shiftForm a b s) P hp hr
    (fun u h => h0 u (fun v => DFunLike.congr_fun h v))
  let ℓ : H →L[ℝ] ℝ := (innerSL ℝ f).comp a
  refine ⟨U.symm ℓ,fun v => ?_⟩
  rw [← hU,U.apply_symm_apply]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

set_option maxHeartbeats 1800000 in
private theorem solve_metric [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x)]
    [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    {s : ℝ} (hs : 0 < s) (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ v : C^∞⟮I₀,M; ℝ⟯, Canonical n hw v (fun p => y p + s * v p) := by
  obtain ⟨b,hg₀,_⟩ := canonical_H1 hd hJ hw hg
  let T : C(M,ℝ) →L[ℝ] Lp ℝ 2 μ₀ := ContinuousMap.toLp 2 μ₀ ℝ
  have upgrade (f : C(M,ℝ)) (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (u : SobolevH1 I₀ M)
      (hu : WeakShift b (2*s) (T ((-2:ℝ) • f)) u) :
      ∃ v : C^∞⟮I₀,M; ℝ⟯, ofSmooth v = u ∧ Canonical n hw v (fun p => f p + s * v p) := by
    obtain ⟨v,rfl⟩ := smooth_of_chartEnergy hd hJ hw b hg₀ (chart_energy hd hJ hw s f hf) hu
    obtain ⟨G,hG,_⟩ := smooth_canonical hd hJ hw v
    let z := G - s • (v : C(M,ℝ))
    have hv : WeakShift b (2*s) (T ((-2 : ℝ) • z)) (ofSmooth v) := by
      rw [weakShift_iff]
      intro w
      have h := (weakShift_iff ..).mp (hg₀ v G hG) w
      rw [shiftForm_apply] at h ⊢
      simp only [z,T,toLp_ofSmooth,map_smul,map_sub,inner_sub_left,real_inner_smul_left] at h ⊢
      linear_combination h
    have hz : z = f := smul_right_injective C(M,ℝ)
      (by norm_num : (-2 : ℝ) ≠ 0) (forcing_unique hv hu)
    have he : (G : M → ℝ) = fun q => f q + s * v q :=
      funext fun q => eq_add_of_sub_eq (congrArg (fun k : C(M,ℝ) => k q) hz)
    exact ⟨v,rfl,he ▸ hG⟩
  have h0 (u : SobolevH1 I₀ M) (h : ∀ v, shiftForm toLp b (2*s) u v = 0) : u = 0 := by
    obtain ⟨v,rfl,hv⟩ := upgrade 0 contMDiff_const u (by rw [weakShift_iff]; simpa using h)
    let z := (v : C(M,ℝ))
    have hc : Canonical n hw z (s • z : C(M,ℝ)) := by
      change Canonical n hw v (fun p => s * v p)
      simpa using hv
    have hh := sup_shift hd hJ hw z _ (v.contMDiff.of_le (by simp)) hc hs
    have hz : z = 0 := by simpa using hh
    apply toLp_injective
    rw [map_zero,toLp_ofSmooth]
    change T z = 0
    rw [hz,map_zero]
  obtain ⟨u,hu⟩ := fredholm toLp b (2*s) (rellich_toLp (E:=E) (M:=M))
    h0 (T ((-2:ℝ) • y))
  obtain ⟨v,_,hv⟩ := upgrade y hy u ((weakShift_iff ..).mpr hu)
  exact ⟨v,hv⟩

/-- Solve L v - s v = y on the given almost complex manifold for *every*
s > 0, with no mean restriction on y. -/
theorem solve_shift (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) {s : ℝ} (hs : 0 < s)
    (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ v : C^∞⟮I₀,M; ℝ⟯, Canonical n hw v (fun p => y p + s * v p) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine with_positive_metric hJ hw ?_
  intro g hc hsm hw' hg
  exact solve_metric hd hJ hw' hg hs y hy

end MAKH.AB.Auxiliary
