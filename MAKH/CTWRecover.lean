module

public import MAKH.CTWSolveTransport
public import MAKH.CTWUnshift
public import MAKH.CTWSolveLaw
public import MAKH.CTWSmoothCanon

@[expose] public section
noncomputable section
open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.CTW
open SobolevH1 AH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

set_option maxHeartbeats 1800000 in
/-- The rank-one correction on real H¹ removes precisely the constant
kernel. Both the kernel equation and the equation with a smooth right hand
side are regularized at shift zero, before applying the maximum principle. -/
theorem nonhom_by_energy (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    (ha : IsCompactOperator (toLp (I:=I₀) (M:=M)))
    (he : ∀ f : C(M,ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ f → ChartEnergy n hw 0 f)
    (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ (v : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw v (fun p => y p + c) := by
  obtain ⟨b,hgreen,_⟩ := canonical_H1 hd hJ hw hg
  let a := toLp (I:=I₀) (M:=M)
  let T : C(M,ℝ) →L[ℝ] Lp ℝ 2 μ₀ := ContinuousMap.toLp 2 μ₀ ℝ
  let e := T (1 : C(M,ℝ))
  let m : SobolevH1 I₀ M →L[ℝ] ℝ := (innerSL ℝ e).comp a
  have upgrade (f : C(M,ℝ)) (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (u : SobolevH1 I₀ M)
      (hu : ∀ v, shiftForm a b 0 u v + m u * ⟪e,a v⟫_ℝ = ⟪T ((-2:ℝ) • f),a v⟫_ℝ) :
      ∃ v : C^∞⟮I₀,M; ℝ⟯, ofSmooth v = u ∧
        Canonical n hw v (fun p => f p + m u / 2) := by
    let z := f + (m u / 2) • (1 : C(M,ℝ))
    have hz : ContMDiff I₀ 𝓘(ℝ) ∞ z := by
      change ContMDiff I₀ 𝓘(ℝ) ∞ (fun x => f x + (m u / 2) * 1)
      exact hf.add (contMDiff_const (c:=(m u / 2) * 1))
    have hu' : WeakShift b (2*0) (T ((-2 : ℝ) • z)) u := by
      rw [mul_zero,weakShift_iff]
      intro v
      change shiftForm a b 0 u v = ⟪T ((-2 : ℝ) • z),a v⟫_ℝ
      have hj := hu v
      simp only [z,e,map_smul,map_add,real_inner_smul_left,inner_add_left] at hj ⊢
      linarith only [hj]
    obtain ⟨v,hv⟩ := smooth_of_chartEnergy hd hJ hw b hgreen (he z hz) hu'
    obtain ⟨g,hg',_⟩ := smooth_canonical hd hJ hw v
    rw [mul_zero,← hv] at hu'
    have hgz : g = z := smul_right_injective C(M,ℝ) (by norm_num : (-2:ℝ) ≠ 0)
      (forcing_unique (hgreen v g hg') hu')
    rw [hgz] at hg'
    refine ⟨v,hv,?_⟩
    simpa only [z,ContinuousMap.coe_add,ContinuousMap.coe_smul,ContinuousMap.coe_one,
      Pi.smul_apply,smul_eq_mul,mul_one,Pi.add_def,Pi.smul_def,Pi.one_def] using hg'
  have hker (u : SobolevH1 I₀ M)
      (hu : ∀ v, shiftForm a b 0 u v + m u * ⟪e,a v⟫_ℝ = 0) : u = 0 := by
    obtain ⟨v,hv,hc⟩ := upgrade 0 contMDiff_const u (by simpa using hu)
    obtain ⟨μ,hμ,hann⟩ := exists_invariant hd hJ hw
    have hv' := v.contMDiff.of_le (m:=2) (by simp)
    simp only [ContinuousMap.zero_apply,zero_add] at hc
    have hm : m u = 0 := by
      have hh := hann v _ hv' continuous_const hc
      simpa using hh
    have hc' : Canonical n hw v 0 := by
      simpa only [hm,zero_div,Pi.zero_def] using hc
    obtain ⟨c,hc⟩ := (kernel_iff_constant hd hJ hw hv').mp hc'
    have heq : a u = c • e := by
      unfold a e T
      rw [← hv,toLp_ofSmooth,← map_smul]
      congr 1
      ext p
      simp [hc p]
    apply toLp_injective
    rw [map_zero]
    change a u = 0
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    calc
      ⟪a u,a u⟫_ℝ = ⟪c • e,a u⟫_ℝ := congrArg (fun w => ⟪w,a u⟫_ℝ) heq
      _ = c * m u := real_inner_smul_left _ _ _
      _ = 0 := by rw [hm,mul_zero]
  obtain ⟨u,hu⟩ := (weak_unshift a b e m ha hker (T ((-2:ℝ) • y))).exists
  obtain ⟨v,_,hv⟩ := upgrade y hy u hu
  exact ⟨v,m u/2,hv⟩

end MAKH.CTW
