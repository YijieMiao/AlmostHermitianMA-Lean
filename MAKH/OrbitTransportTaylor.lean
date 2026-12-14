module

public import MAKH.OrbitTransportSmooth

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}


theorem triple_radial_change
    {g : ∀ x : M, TangentSpace I₀ x → TangentSpace I₀ x → TangentSpace I₀ x → ℝ}
    (hg : SmoothTriple E g) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : M} {v : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)},
    Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P →
    (∀ Z, P 0 Z = Z) →
    (∀ t ∈ Icc (0:ℝ) 1, P t v = curveVelocity I₀ (maximalGeodesic I₀ M x v) t) →
    ∀ V X Y : TangentSpace I₀ x, ‖V‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
    ∀ t ∈ Icc (0:ℝ) 1,
      ‖g (maximalGeodesic I₀ M x v t) (P t V) (P t X) (P t Y) - g x V X Y‖ ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hb⟩ := triple_estimate_uniform hg
  refine ⟨C,hC,?_⟩
  intro x v P hP h0 hv V X Y hV hX hY t ht
  let γ := maximalGeodesic I₀ M x v
  let F := fun t ↦ g (γ t) (P t V) (P t X) (P t Y)
  have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (deriv F a) a ∧ ‖deriv F a‖ ≤ C * ‖v‖ := by
    have hγ := radial_md x v a
    have hv' := (hP a ha).2 V
    have hx := (hP a ha).2 X
    have hy := (hP a ha).2 Y
    obtain ⟨d,hd,hd'⟩ := hb _ γ a rfl hγ (fun u ↦ P u V) (fun u ↦ P u X) (fun u ↦ P u Y)
      (hv'.1.mdifferentiableAt (by simp)) (hx.1.mdifferentiableAt (by simp))
      (hy.1.mdifferentiableAt (by simp)) hv'.2 hx.2 hy.2
      ((hP.norm ha V).trans_le hV) ((hP.norm ha X).trans_le hX) ((hP.norm ha Y).trans_le hY)
    have hsp : ‖curveVelocity I₀ γ a‖ = ‖v‖ := by
      rw [← hv a ha,hP.norm ha]
    have he : deriv F a = d := hd.deriv
    rw [he,← hsp]
    exact ⟨hd,hd'⟩
  have he {y : M} (U W Z : TangentSpace I₀ y) (hy : y=x) (hu : U=V) (hw : W=X) (hz : Z=Y) :
      g y U W Z = g x V X Y := by subst y;rw [hu,hw,hz]
  have hh : F 0 = g x V X Y :=
    he _ _ _ (maximalGeodesic_zero x v) (h0 V) (h0 X) (h0 Y)
  have hh' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha ↦ (h a ha).1.hasDerivWithinAt) (fun a ha ↦ (h a ha).2)
    (left_mem_Icc.mpr zero_le_one) ht
  rw [hh,sub_zero,Real.norm_of_nonneg ht.1] at hh'
  exact hh'.trans (mul_le_of_le_one_right (by positivity) ht.2)

theorem radial_taylor
    (hf : ∀ p : M, ∀ v : E × E × E, v.1 ∈ (extChartAt I₀ p).target →
      ContDiffAt ℝ ∞ (inPairChart E f p) v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : M} {v : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)},
    Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P →
    (∀ Z, P 0 Z = Z) →
    (∀ t ∈ Icc (0:ℝ) 1, P t v = curveVelocity I₀ (maximalGeodesic I₀ M x v) t) →
    ∀ X Y : TangentSpace I₀ x, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖f (maximalGeodesic I₀ M x v 1) (P 1 X) (P 1 Y) - f x X Y -
        pairSlope f x x X Y v‖ ≤ C * ‖v‖^2 := by
  obtain ⟨C,hC,hb⟩ := triple_radial_change (pairSlope_smooth hf)
  refine ⟨C,hC,?_⟩
  intro x v P hP h0 hv X Y hX hY
  let γ := maximalGeodesic I₀ M x v
  let L := pairSlope f x x X Y
  let F := fun t : ℝ ↦ f (γ t) (P t X) (P t Y) - t * L v
  have h1 : SmoothPair E f := fun p w hw => (hf p w hw).of_le (by simp)
  have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (deriv F a) a ∧ ‖deriv F a‖ ≤ C * ‖v‖^2 := by
    have hx := (hP a ha).2 X
    have hy := (hP a ha).2 Y
    have hd := pairSlope_deriv h1 _ (mem_extChartAt_source _) (radial_md x v a)
      (fun s => P s X) (fun s => P s Y) (hx.1.mdifferentiableAt (by simp))
      (hy.1.mdifferentiableAt (by simp)) hx.2 hy.2
    rw [← hv a ha] at hd
    have hd' : HasDerivAt F (pairSlope f (γ a) (γ a) (P a X) (P a Y) (P a v) - L v) a := by
      simpa only [one_mul] using! hd.sub ((hasDerivAt_id' a).mul_const (L v))
    rw [hd'.deriv]
    refine ⟨hd',?_⟩
    let V := ‖v‖⁻¹ • v
    have hV : ‖V‖ ≤ 1 := by
      by_cases h : v = 0
      · simp [V,h]
      simp [V,norm_smul,h]
    have hv' : ‖v‖ • V = v := by
      by_cases h : v = 0
      · simp [h]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
    have hb' := hb hP h0 hv V X Y hV hX hY a ha
    have he := mul_le_mul_of_nonneg_left hb' (norm_nonneg v)
    rw [← Real.norm_of_nonneg (norm_nonneg v),← norm_smul,smul_sub,← map_smul,← map_smul,
      ← map_smul,hv',Real.norm_of_nonneg (norm_nonneg v)] at he
    exact he.trans_eq (by ring)
  have he {y : M} (W Z : TangentSpace I₀ y) (hy : y=x) (hw : W=X) (hz : Z=Y) :
      f y W Z = f x X Y := by subst y;rw [hw,hz]
  have hh : F 0 = f x X Y := by
    simp only [F,zero_mul,sub_zero]
    exact he _ _ (maximalGeodesic_zero x v) (h0 X) (h0 Y)
  have hh' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha ↦ (h a ha).1.hasDerivWithinAt) (fun a ha ↦ (h a ha).2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hh,sub_zero,norm_one,mul_one] at hh'
  simp only [F,one_mul,sub_right_comm _ (L v)] at hh'
  exact hh'

end MAKH.Orbit


