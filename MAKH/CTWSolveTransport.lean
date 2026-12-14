module

public import MAKH.CTWSolveRegular
public import TauCeti.Analysis.Sobolev.W1p.Restriction

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold ENNReal Distributions InnerProductSpace

namespace MAKH.CTW
open SobolevH1

open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A coordinate change of variables on *smooth functions only*.
On a smaller chart there are smooth uniformly elliptic coefficients and
a smooth forcing. For each compactly supported test the Euclidean residual
integral equals a global smooth test of the actual volume residual. This
condition does not mention the existence or regularity of any solution. -/
def ChartEnergy (n : ℕ) (hw : IsPositiveForm J ωg) (s : ℝ) (y : C(M,ℝ)) : Prop :=
  ∀ (p : M) (L : E ≃L[ℝ] F₀) (Ω : Opens F₀), L (extChartAt I₀ p p) ∈ Ω →
    MapsTo L.symm Ω (extChartAt I₀ p).target →
    ∀ T : SobolevH1 I₀ M →L[ℝ] W1p volume Ω 2,
      (∀ v : C^∞⟮I₀,M; ℝ⟯,
        W1p.value (T (ofSmooth v)) =ᵐ[volume.restrict (Ω : Set F₀)]
          (fun z => v ((extChartAt I₀ p).symm (L.symm z))) ∧
        W1p.gradient (T (ofSmooth v)) =ᵐ[volume.restrict (Ω : Set F₀)]
          (fun z => gradient (fun q => v ((extChartAt I₀ p).symm (L.symm q))) z)) →
      ∃ (V : Opens F₀) (hV : V ≤ Ω) (a : F₀ → Matrix d₀ d₀ ℝ)
        (β : F₀ → F₀) (c f : F₀ → ℝ) (lo hi : ℝ),
        L (extChartAt I₀ p p) ∈ V ∧ UniformlyEllipticOn (V : Set _) a lo hi ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V) ∧
        ContDiffOn ℝ ∞ β V ∧ ContDiffOn ℝ ∞ c V ∧ ContDiffOn ℝ ∞ f V ∧
        MemLp (fun x => energyIntegrand (a x) (β x) (c x)) ⊤ (volume.restrict (V : Set _)) ∧
        MemLp f 2 (volume.restrict (V : Set _)) ∧
        ∀ φ : 𝓓(V, ℝ), ∃ ψ : C^∞⟮I₀,M; ℝ⟯,
          ∀ (v : C^∞⟮I₀,M; ℝ⟯) (g : C(M,ℝ)), Canonical n hw v g →
          energyFormH1 a β c (W1p.restrictL hV (T (ofSmooth v)))
            (W1p.ofTestFunctionₗ volume V 2 φ) - (∫ x in (V : Set _), f x * φ x) =
          (∫ q, ψ q * (-2 * g q) ∂μ₀) + (2*s) * (∫ q, v q * ψ q ∂μ₀) -
            (∫ q, ψ q * (-2 * y q) ∂μ₀)

omit [ConnectedSpace M] in
set_option maxHeartbeats 750000 in
/-- Pass a smooth change of variables to the energy completion. Apply
interior elliptic regularity in each coordinate domain, then glue the
smooth local representatives using the support of Riemannian volume. -/
theorem smooth_of_chartEnergy (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀)
    (hgreen : ∀ (v : C^∞⟮I₀,M; ℝ⟯) (f : C(M,ℝ)), Canonical n hw v f →
      WeakShift b 0 (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • f)) (ofSmooth v))
    {s : ℝ} {y : C(M,ℝ)} (he : ChartEnergy n hw s y) {u : SobolevH1 I₀ M}
    (hu : WeakShift b (2*s) (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • y)) u) :
    ∃ v : C^∞⟮I₀,M; ℝ⟯, ofSmooth v = u := by
  suffices ∃ v : C^∞⟮I₀,M; ℝ⟯, toLp u =ᵐ[μ₀] v by
    obtain ⟨v,hv⟩ := this
    exact ⟨v,toLp_injective (Lp.ext ((toLp_ofSmooth_ae_eq v).trans hv.symm))⟩
  apply smooth_of_local
  intro p
  obtain ⟨L,_,hL⟩ := exists_equiv_map_addHaar_eq_smul_volume (I:=I₀) p
  have hq : QuasiMeasurePreserving L (Module.finBasis ℝ E).addHaar volume := by
    rw [ENNReal.smul_def] at hL
    exact QuasiMeasurePreserving.of_map_le_smul L.continuous.measurable hL.le
  obtain ⟨Ω,hp,ht,T,hT,ht'⟩ := exists_continuousLinearMap_w1p_extChartAt (I:=I₀) p L
  obtain ⟨V,hV,a,β,c,f,lo,hi,hp',hel,ha,hβ,hc,hf,hcoeff,hlp,hform⟩ :=
    he p L Ω hp ht T hT
  let R := (W1p.restrictL (mu:=volume) (p:=2) hV).comp T
  have hwk : ∀ φ : 𝓓(V, ℝ),
      energyFormH1 a β c (R u) (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in (V : Set _), f x * φ x := by
    intro φ
    obtain ⟨ψ,hψ⟩ := hform φ
    let t := W1p.ofTestFunctionₗ volume V 2 φ
    let Z := ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • y)
    have htest (w : SobolevH1 I₀ M) :
        energyFormH1L hcoeff (R w) t - (∫ x in (V : Set _), f x * φ x) =
        shiftForm toLp b (2*s) w (ofSmooth ψ) - ⟪Z,toLp (ofSmooth ψ)⟫_ℝ := by
      refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro v
      obtain ⟨_,g,_,hg,hcg,_⟩ := exists_normalized_deriv (μ:=Measure.dirac p)
        hd hJ hw (v.contMDiff.of_le (by simp))
      let G : C(M,ℝ) := ⟨g,hcg⟩
      have h₁ := (weakShift_iff ..).mp (hgreen v G hg) (ofSmooth ψ)
      have h₂ := hψ v G hg
      rw [energyFormH1L_apply]
      change energyFormH1 a β c (W1p.restrictL hV (T (ofSmooth v))) _ - _ = _
      rw [h₂]
      rw [shiftForm_apply,inner_toLp_ofSmooth] at h₁ ⊢
      unfold Z
      rw [toLp_ofSmooth, ContinuousMap.inner_toLp] at h₁ ⊢
      simp only [conj_trivial, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_ofClass]
        at h₁ ⊢
      rw [← h₁]
      ring
    have h := htest u
    have hu' : shiftForm toLp b (2*s) u (ofSmooth ψ) = ⟪Z,toLp (ofSmooth ψ)⟫_ℝ :=
      (weakShift_iff ..).mp hu (ofSmooth ψ)
    rw [energyFormH1L_apply,hu',sub_self] at h
    exact sub_eq_zero.mp h
  obtain ⟨g,hg,hae⟩ := smooth_of_test_equation hel ha hβ hc hf hcoeff hlp hwk
  have h0 := (W1p.value_restrictL_ae hV (T u)).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV) (ht' u))
  exact local_smooth_of_chart u p L hq V.isOpen hp'
    (ht.mono_left (SetLike.coe_subset_coe.mpr hV)) hg (h0.symm.trans hae)

/-- A single shift threshold works for every right hand side admitting
the smooth chart integration formula. -/
theorem solve_of_chartEnergy (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S ≤ s → ∀ y : C(M,ℝ), ChartEnergy n hw s y →
      ∃ v : C^∞⟮I₀,M; ℝ⟯, Canonical n hw v (fun p => y p + s * v p) := by
  obtain ⟨b,hg₀,hsol⟩ := canonical_H1 hd hJ hw hg
  refine ⟨1+‖b‖^2,by positivity,?_⟩
  intro s hs y he
  have hs' : 1+‖b‖^2 ≤ 2*s := by linarith [sq_nonneg ‖b‖]
  obtain ⟨u,hu⟩ := (hsol s hs' (ContinuousMap.toLp 2 μ₀ ℝ y)).exists
  rw [← map_smul] at hu
  obtain ⟨v,rfl⟩ := smooth_of_chartEnergy hd hJ hw b hg₀ he hu
  obtain ⟨_,f,_,hf,hc,_⟩ := exists_normalized_deriv (μ:=Measure.dirac (Classical.arbitrary M))
    hd hJ hw (v.contMDiff.of_le (by simp))
  let G : C(M,ℝ) := ⟨f,hc⟩
  let z := G - s • (v : C(M,ℝ))
  have hv : WeakShift b (2*s) (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • z)) (ofSmooth v) := by
    rw [weakShift_iff]
    intro w
    have hG := (weakShift_iff ..).mp (hg₀ v G hf) w
    rw [shiftForm_apply] at hG ⊢
    simp only [z,toLp_ofSmooth,map_smul,map_sub,inner_sub_left,real_inner_smul_left] at hG ⊢
    linear_combination hG
  have hz : z = y := smul_right_injective C(M,ℝ)
    (by norm_num : (-2 : ℝ) ≠ 0) (forcing_unique hv hu)
  have hh : f = fun q => y q + s * v q := by
    funext q
    exact eq_add_of_sub_eq (congrArg (fun k : C(M,ℝ) => k q) hz)
  exact ⟨v, hh ▸ hf⟩

end MAKH.CTW
