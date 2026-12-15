module
public import DiniEndpoint.ABAUXDisk
/-! Construction of a comparison point from a chain bounded in weighted score. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N j : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

theorem comparison_point (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (ho : Original E o P K C) (hi : LogVolume n hw o F)
    (hreg : Regularized E F Ω T B f)
    (hΩ : CommonModulus Ω R) (hT : 0 < T) (hR : T ≤ R^2) (hunit : T ≤ 1)
    (hjets : JetEstimate n hw H B G)
    (hpar : DiskParameters p κ A C B H D G L U Q)
    (hV : Chain n hw o f T N V) (hj : j+1 < N)
    (hte : t = time T N (j+1)) (hme : μ = mu Ω t)
    (hβ : β = μ+(t*μ/(P/K))^(1/3:ℝ))
    (hβ' : β ≤ 1) (hβD : D*β ≤ 1) (hsm : 2*L*U*β ≤ 1/8)
    (hbound : ∀ i ≤ N, maximum E p K P κ A C (V i) ≤ H)
    (hhigh : 1/4 < maximum E p K P κ A C (V (j+1))) :
    ∃ (ρ : ℝ) (x : M) (X z : TangentSpace I₀ x),
      ComparisonPoint n hw o F (V j) (V (j+1)) (V (j+2)) f Ω T B p K P κ A C
        H D G t μ β ρ L U Q x X z := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  have hB := zero_le_one.trans hpar.regularizer
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  have hD : 8*B ≤ D := by rw [hpar.jets]; linarith only [hB,hpar.height]
  have hD' : 0 ≤ D := (by positivity : 0 ≤ 8*B).trans hD
  have hL := zero_lt_one.trans_le hpar.large
  have hU := (show 0 ≤ 4*D by positivity).trans hpar.geometry
  have ht : 0 < t := hte.symm ▸ time_pos hT _ _
  have ht' : t ≤ T := hte.symm ▸ time_le hT _ _
  have ht₂ : time T N (j+2) = 2*t := (time_double hj).trans (congrArg (2*·) hte.symm)
  have ht₃ : 2*t ≤ T := ht₂ ▸ time_le hT N (j+2)
  have hμ : 0 < μ := hme.symm ▸ mu_pos hΩ.positive hΩ.nonnegative ⟨ht,ht'.trans hR⟩
  have hm : mu Ω (2*t) ≤ 2*μ := by
    rw [hme]
    exact hΩ.double _ ⟨ht.le,ht'.trans hR⟩
  obtain ⟨hb,h3⟩ := cube_cost hP hK ht hμ rfl hβ
  have hb' := hμ.trans_le hb
  obtain ⟨ρ,hr,he⟩ := disk_radius hL ht hK hμ hb
  obtain ⟨hρ,hs⟩ := radius_comparison hP hK hpar.large hb' hβ' hr he h3
  have hclose := hV.near hd hJ hi hT hΩ.positive hR hΩ.mono hΩ.nonnegative hB hreg.close
  have bounds (i : ℕ) (hi' : i ≤ j+2) : JetBound E o (V i) P K C D G t μ := by
    have hiN : i ≤ N := by omega
    obtain ⟨g,hg⟩ := hV.has_log hi i hiN
    have ht1 : time T N i ≤ 2*t := by
      rw [← ht₂]
      unfold time
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (by norm_num) (by norm_num) (Nat.sub_le_sub_left hi' _)) hT.le
    have ht0 := time_pos hT N i
    have hμi := mu_pos hΩ.positive hΩ.nonnegative (t:=time T N i) ⟨ht0,(time_le hT _ _).trans hR⟩
    have hmi := (mu_mono hΩ.positive hΩ.mono ⟨ht0,(time_le hT _ _).trans hR⟩
      ⟨by positivity,ht₃.trans hR⟩ ht1).trans hm
    rw [hpar.jets]
    refine hjets p o _ g P K κ A C t μ ho hg hpar.exponent hpar.kappa.1 ht hμ
      (hbound i hiN) ?_ ?_ ?_
    · intro x
      refine (hclose i hiN x).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ht1 (by positivity :
        0 ≤ 2*B)) hmi hμi.le (by positivity)).trans_eq (by ring)
    · rw [mul_assoc]
      exact (mul_le_mul hD ((mul_le_of_le_one_left hμ.le (ht'.trans hunit)).trans hb)
        (by positivity) hD').trans hβD
    · rw [← hpar.jets]
      refine (mul_le_mul_of_nonneg_left hs hD').trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hβD
  have b₀ := bounds j (by omega)
  have b₁ := bounds (j+1) (by omega)
  have b₂ := bounds (j+2) (by omega)
  have gap (i : ℕ) (h : i ≤ j+2) (x y) (hx : dist x y ≤ ρ) :
      |phase E P κ A C (V i) y - phase E P κ A C (V (j+1)) x| ≤ Q*β := by
    rw [hpar.phaseCost]
    exact (bounds i h).gap b₁ hP ho.order hpar.hessian hD' hpar.amplitude hpar.kappa
      (ht'.trans hunit) hb hμ.le hr.le hρ hs hx
  have dif (i : ℕ) (h : i ≤ j+2) (x : M) :
      |V (j+2) x-V i x| ≤ U*t*μ/2 := by
    have hx := abs_sub_le (V (j+2) x) (o x) (V i x)
    rw [abs_sub_comm (o x)] at hx
    have hu := mul_le_mul_of_nonneg_right hpar.geometry (mul_nonneg ht.le hμ.le)
    linarith only [hx,(bounds i h).close x,b₂.close x,hu]
  obtain ⟨x,X,z,hpeak,hpen,hph⟩ := peak_for_triple b₀.smooth b₁.smooth b₂.smooth
    hpar.exponent hK hP hpar.kappa.1 (by linarith only [hpar.height] : 1 ≤ H)
    hL ht hU hμ hb hr he hpar.boundary ((mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 2*L*U)).trans hsm)
    hpar.power hpar.variation (fun x => (dif (j+1) (by omega) x).trans
      (half_le_self (by positivity))) (dif j (by omega))
    (hbound j (by omega)) (hbound (j+1) hj.le) hhigh
    (fun x y h => ⟨gap _ (by omega) x y h,gap _ (by omega) x y h,gap _ le_rfl x y h⟩)
  refine ⟨ρ,x,X,z,hi,ho,hreg,?_,?_,b₀,b₁,b₂,hbound _ (by omega),hbound _ hj.le,
    hbound _ hj,hhigh,ht,ht₃,ht'.trans hunit,hme,hm,hμ,hb,hβ',h3,hr,he,hpeak,hpen,hph⟩
  · rw [hte]
    exact hV.step j (by omega)
  · rw [← ht₂]
    exact hV.step _ hj

end MAKH.AB.Auxiliary
