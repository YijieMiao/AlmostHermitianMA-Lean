module

public import MAKH.OrbitDriftBound
public import MAKH.OrbitAbsorptionScale
public import MAKH.OrbitTransportHessian
public import MAKH.AccelPair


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

variable [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint

open MAKH.OrbitCenter CovariantDerivative

open Mollify
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096

set_option maxHeartbeats 12500000 in
/-- Global weighted maximum argument. All scale and weight constants
are chosen before the data or the solution are introduced. -/
theorem uniform_smooth_estimate (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Icc 0 R)) (hΩ₀ : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hzero : Ω 0 = 0)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (A : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T := by
  obtain ⟨B,C,A₁,K₁,hB,_,hA₁,hK₁,θ,hs,hmo,hp,hi,_,_,halt⟩ :=
    intrinsic_obstruction hd hn hj hw hχ hg hR hR' hm hΩ₀ hzero hΩ hD A
  have hm' := hm.mono (Ioc_subset_Icc_self (a:=0) (b:=R))
  have hΩ' : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t := fun t h => hΩ₀ t (Ioc_subset_Icc_self h)
  obtain ⟨G,hG,hgrad⟩ := (global_estimates hd hn hj hw hχ hg hR hR' hm' hΩ' hΩ A).2
    (dini_half_implies_one hR hm' hΩ' hD)
  obtain ⟨Z,_,hzero'⟩ := uniform_zero_order hd hj hw hχ A
  obtain ⟨N,hN,hnabla⟩ := corrected_metric hj hw hg
  obtain ⟨A₀,hA₀,hlocal⟩ := Orbit.hessian_in_units hj hw hg hχ hG.le n
  obtain ⟨D,σ,hD',hσ,hdrift⟩ := drift_control hj hw hg hA₀.le hG.le hA₁.le hK₁.le
  obtain ⟨C₀,η,hC₀,hη,hpair⟩ :=
    Accel.pair_error hj hw hg hA₀.le hG.le hA₁.le hK₁.le hD'.le
  let P₁ := absorptionConstant B C₀ N
  have hP₁ : 0 ≤ P₁ := absorption_nonneg hB.le hC₀.le hN.le
  let a := 2*(P₁+1)
  let d := 2*P₁^2+1
  have ha : 0 < a := by unfold a; positivity
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨ρ,G₁,G₂,_,_,hg₂,halt'⟩ := halt a d ha hd'
  let w₀ := Real.exp (-(a/d)*(Real.exp (d*Z)-1))
  have hw₀ : 0 < w₀ := Real.exp_pos _
  obtain ⟨δ,k,hδ,_,hscale⟩ :=
    absorption_scale (M:=M) (lt_min hσ hη) hw₀ hP₁ hG.le hg₂ a d Z
  obtain ⟨T,hT,hbound⟩ := halt' δ k hδ
  refine ⟨T,hT,?_⟩
  intro φ F b hu hφ hF hmod
  let W := fun y => Real.exp (profilePhi a d (φ y))
  let K := sSup (hessianValues (I:=I₀) φ W)
  let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
  rcases hbound φ F b hu hφ hF hmod with h|⟨hk,hK,_,_,hpeak,_,x,h,hspec⟩
  · exact h
  exfalso
  let r := √(cost intervalLaw id B h)
  let L := m * W x * Real.exp (-gaugeI θ r)
  let w := fun y => profilePhi a d (φ y)
  let p := 2 - θ r
  let q := r * deriv (fun t => 2 - θ t) r
  let W' := base (I:=I₀) w x
  let ξ := fderiv ℝ W' 0
  obtain ⟨hr,hrδ,hrR,hp',hq,hKW,hL,_,hz,_,hrep,hg',_,P,U,hP,h0,hvel,hpc,huc,hU,htest⟩ := hspec
  choose P₀ hrad using fun X : TangentSpace I₀ x => Accel.radial_exists (x:=x) X
  obtain ⟨hfirst,X,hX,hfail⟩ := htest P₀ hrad
  have hh : ContinuousOn h Paired.segment := fun z hz =>
    (hrep z hz).1.continuousAt.continuousWithinAt
  have hc : cost intervalLaw id B h = r^2 := (Real.sq_sqrt (Real.sqrt_pos.mp hr).le).symm
  have hb (z) (hz' : z ∈ Paired.segment) : ‖h z‖ ≤ 4*r :=
    (hrep z hz').2.2.1.trans (small_profile hr)
  let t := |ξ X|+|ξ (J x X)|
  have hJX : ‖J x X‖ = 1 := by
    apply Eq.trans _ hX
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  have ht : t ≤ 2*‖ξ‖ := by
    have hf (Y : TangentSpace I₀ x) (hY : ‖Y‖ = 1) : |ξ Y| ≤ ‖ξ‖ := by
      rw [← Real.norm_eq_abs]
      exact (ξ.le_opNorm Y).trans_eq (by rw [hY,mul_one])
    exact (add_le_add (hf X hX) (hf _ hJX)).trans_eq (two_mul _).symm
  obtain ⟨hlip,hgφ⟩ := hgrad φ F b hu hF hmod
  have hval (y) : φ y ∈ Icc (-Z) 0 := ((hzero' φ F b hu hF).2 y).1
  have hlow : w₀ ≤ W x := (profile_weight_interval a d Z _ ha hd' (hval x).1 (hval x).2).1
  have ht₀ : 0 ≤ t := by unfold t; positivity
  obtain ⟨hsmall,hW,_,htL,hσ',hξ⟩ :=
    hscale hval hlip hk hlow hKW hr hrδ ht₀ (ht.trans (by gcongr)) hg'
  have hrσ : 4*r < σ := (lt_min_iff.mp hσ').1
  have hrη : r < η := by linarith only [hr,(lt_min_iff.mp hσ').2]
  have hξ' : t * (4*r) ≤ 1 := (mul_le_mul_of_nonneg_right ht (by positivity)).trans hξ
  have hξ'' : r * ‖ξ‖ ≤ 1 := by
    change 2 * ‖ξ‖ * (4*r) ≤ 1 at hξ
    linarith only [hξ]
  have hℓ (y : M) (hy : dist x y ≤ 4*r) :=
    hlocal hu (hφ.of_le (by simp)) hgφ hpeak.2 hK.le hL x y
      (show 0 < W y from Real.exp_pos _) (hW y hy) hKW
  have hgφ' (y) := mvf_bound (hgφ y)
  obtain ⟨hcu,heu⟩ := hfirst (raw J x X X)
  obtain ⟨hcf,hef⟩ := hdrift x h hr hrσ hh hz hb P U hP h0 hvel hpc huc hU ξ hp' hL
    P₀ hrad φ hφ hgφ' hℓ X hX hξ' htL hcu heu
  have hEnd := hpair x h hr hrη hh hz hb P U hP h0 hpc huc hU ξ hξ'' hp' hL
    P₀ hrad φ hφ (hgφ' x) hℓ X hX hcf hef
  obtain ⟨_,_,_,_,hqe,hq'⟩ := quadratic_gauge (show r ∈ Ioo 0 (R/4/2) from ⟨hr,hrR⟩)
    hs hmo hi
  have hqm : -1 ≤ q := by
    change q = -r * deriv θ r at hqe
    linarith only [hqe,(abs_le.mp hq).2]
  have hdp : 2*(absorptionConstant B C₀ N)^2 ≤ d := le_add_of_nonneg_right zero_le_one
  have hpp : p ≤ 2 := sub_le_self _ (hp r hr).le
  exact hfail.not_ge (radial_absorption hj hw hg hφ (hval x).2 hB.le hC₀.le hN.le
    (hnabla x).1 hr (zero_lt_one.trans_le hL) hp' hpp hqm hq' hh hb hc (le_refl a) hdp hd'
    P₀ X hX (∫ z, endProjected J φ x h P U ξ p z X ∂intervalLaw) hsmall hEnd)

end MAKH.Profile
