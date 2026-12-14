module

public import MAKH.OrbitRadial
public import MAKH.OrbitCentral
public import MAKH.UnitaryMetric


@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint
open MAKH.OrbitCenter CovariantDerivative


set_option maxHeartbeats 3200000

/-- Recenter each vector in the small fiber separately. A Hessian bound
in the local L units suffices, with no Hessian estimate away from this ball. -/
theorem spread_jet {G A : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) :
    ∃ G₁ C δ : ℝ, 0 ≤ G₁ ∧ 0 ≤ C ∧ 0 < δ ∧
    ∀ {φ : M → ℝ} {x : M} {r L : ℝ}, ContMDiff I₀ 𝓘(ℝ) ∞ φ →
    (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) → 1 ≤ L → r < δ →
    (∀ y : M, dist x y ≤ 8*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) →
    ∀ v : TangentSpace I₀ x, ‖v‖ ≤ 8*r →
      ‖fderiv ℝ (base (I:=I₀) φ x) v‖ ≤ G₁ ∧ ‖Jet.d2 (base (I:=I₀) φ x) v‖ ≤ 2*C*L := by
  obtain ⟨δ,D,hδ,hD,hu⟩ := uniform_normal_change (I:=I₀) (M:=M)
  have hd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨2*(G*D),G*D+2*A*D*D,δ/8,by positivity,by positivity,by positivity,?_⟩
  intro φ x r L hφ hg hL hr hH v hv
  let y := riemannianExp I₀ M x v
  have hy : dist x y ≤ 8*r := (dist_riemannianExp_le (I:=I₀) x v).trans hv
  have hL' := zero_lt_one.trans_le hL
  have h1 : ‖fderiv ℝ (base (I:=I₀) φ y) 0‖ ≤ G := by
    have he : fderiv ℝ (base (I:=I₀) φ y) 0 = mvfderiv I₀ φ y :=
      ContinuousLinearMap.ext fun Y => (central_jet hφ y Y).1
    exact he ▸ hg y
  have h2 : ‖Jet.d2 (base (I:=I₀) φ y) 0‖ ≤ 2*(A*L) := by
    refine Jet.bilinear_bound (by positivity)
      ((base_smooth (I:=I₀) hφ y).contDiffAt.isSymmSndFDerivAt (by simp)) ?_
    intro X hX
    rw [(central_jet hφ y X).2]
    apply (hH y hy X X).trans
    calc
      _ ≤ A*L*1*1 := by gcongr
      _ = _ := by ring
  obtain ⟨e,j,Q,hQ,h0,hQ₁,hQ₂,he⟩ := hu x v (by linarith only [hr,hv])
  let w := e.symm v
  let f := base (I:=I₀) φ y ∘ j
  let g := base (I:=I₀) φ x ∘ e
  have ht : g =ᶠ[𝓝 w] fun t => (1:ℝ) • (f ∘ Q) t + 0 := by
    filter_upwards [he] with t ht
    simp only [g,f,one_smul,add_zero,Function.comp_apply,base,ht,y]
  have hs := base_smooth (I:=I₀) hφ y
  have hf : ContDiffAt ℝ 2 f (Q w) :=
    ((hs.comp (j.toContinuousLinearEquiv.contDiff)).of_le (by simp)).contDiffAt
  have hfn := frame_bounds j hs (Q w)
  rw [h0,map_zero] at hfn
  have hf1 : ‖fderiv ℝ f (Q w)‖ ≤ G := by rw [h0]; exact hfn.1.trans_le h1
  have hf2 : ‖Jet.d2 f (Q w)‖ ≤ 2*(A*L) := by rw [h0]; exact hfn.2.trans_le h2
  obtain ⟨hg₁,hg₂⟩ := recenter_bounds hf (hQ.of_le (by simp)) hQ₁ hQ₂ hf1 hf2 (by norm_num) ht
  have hgn := frame_bounds e (base_smooth (I:=I₀) hφ x) w
  rw [show e w = v from e.apply_symm_apply _] at hgn
  refine ⟨hgn.1.symm.trans_le hg₁,hgn.2.symm.trans_le (hg₂.trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg hG hd.le)]

theorem gain_from_sup {φ W : M → ℝ} {θ : ℝ → ℝ} {m B G ρ r : ℝ} {x : M}
    {h : ℝ → TangentSpace I₀ x} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hw : 0 < W x) (hG : 0 ≤ G) (hr : 0 < r) (hρ : 0 < ρ)
    (hh : ContinuousOn h Paired.segment)
    (hb : ∀ t ∈ Paired.segment, ‖h t‖ ≤ ρ ∧ ‖h t‖ ≤ 4*r)
    (hc : cost intervalLaw id B h = r^2)
    (he : paperRatio (I:=I₀) φ W θ B x h = m)
    (hg : ∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ (base (I:=I₀) φ x) v‖ ≤ G) :
    m * W x * Real.exp (-gaugeI θ r) * r ≤ 4*G := by
  let U := base (I:=I₀) φ x
  have hu : ContDiff ℝ ∞ U := base_smooth hφ x
  have hb' : ∀ᵐ z ∂intervalLaw, ‖U (h z) - U 0‖ ≤ G * (4*r) := by
    filter_upwards [Paired.ae_segment] with z hz
    apply (orbit_lip hu hg (h z) 0 (hb z hz).1 (by simpa using hρ.le)).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (hb z hz).2 hG
  have hv := norm_integral_le_of_norm_le_const hb'
  have hi : Integrable (fun z => U (h z)) intervalLaw := Paired.law_int (hu.continuous.comp_continuousOn hh)
  rw [integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul,mul_one,Real.norm_eq_abs] at hv
  rw [paperRatio,hc,penalty,Real.sqrt_sq hr.le,div_eq_iff (by positivity)] at he
  change (∫ t, U (h t) ∂intervalLaw) - φ x = _ at he
  have h0 : U 0 = φ x := base_zero _ _
  rw [h0,he] at hv
  apply le_of_mul_le_mul_right _ hr
  linarith only [(le_abs_self _).trans hv]

end MAKH.Profile
