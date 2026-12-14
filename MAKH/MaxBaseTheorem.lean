module

public import MAKH.MaxBasePositive
public import MAKH.MaxBaseResult
public import MAKH.GeoPathCompat
public import MAKH.MaxGauge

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


set_option maxHeartbeats 3000000 in
/-- MA Lemma 3.1 for a family of smooth solutions, in intrinsic tangent
spaces. B and the quotient constant are fixed before the weight and the
gauge. The weight enters through a common positive lower bound and one
radius of factor-two comparison. -/
theorem profile_on_manifold_with_controls (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (n : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ 8*C+4 < B ∧
    ∀ (θ : ℝ → ℝ) (R : ℝ), 0 < R → ContinuousOn θ (Ioi 0) → MonotoneOn θ (Ioc 0 R) →
      (∀ t ∈ Ioc 0 R, 0 ≤ θ t) → IntegrableOn (fun t => θ t / t) (Ioc 0 R) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t) →
    ∀ w r : ℝ, 0 < w → 0 < r →
    ∃ ρ L k : ℝ, 0 < ρ ∧ ρ ≤ r ∧ 0 ≤ L ∧ 0 < k ∧
    ∀ (φ F W : M → ℝ) (b K : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) → ContMDiff I₀ 𝓘(ℝ) ∞ W →
      (∀ x, w ≤ W x) → (∀ x y, dist x y ≤ r → W y ≤ 2 * W x) →
      IsGreatest (tangentPeaks (I:=I₀) φ W) K → k ≤ K →
      ProfileMaximum (I:=I₀) φ W θ K B ρ C L ∧
      16*L ≤ K*ρ*√(1/3) ∧
      ∀ x (v : TangentSpace I₀ x), ‖v‖ ≤ ρ →
        ‖fderiv ℝ (tangentPotential I₀ φ W x) v‖ ≤ L ∧
        ‖Jet.d2 (tangentPotential I₀ φ W x) v‖ ≤ C*K := by
  obtain ⟨δ,D,hδ,hD,hd⟩ := uniform_normal_change (I:=I₀) (M:=M)
  obtain ⟨A,hA,ha⟩ := paired_lower hJ hw hχ (center_metric J ωg hm) hG n
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let C := 2*(D+(2*(1+A))*D*D)
  let B := 8*C+5
  have hC : 0 < C := by unfold C; positivity
  have hB : 0 < B := by unfold B; positivity
  have hb : 8*C+4 < B := by unfold B; linarith
  refine ⟨B,C,hB,hC,hb,?_⟩
  intro θ R hR hc hmo hn hi hgain w r hw' hr
  obtain ⟨η,hη,hηR,hη'⟩ := gauge_slope_window hR hmo hn hi
  let ρ := min (min δ r) (η/2 / √(1+B))
  let L := 2*(G/w*D)
  let k := max (max (1/w) (G/w)) (16*L / (ρ * √(1/3)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ₁ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃ : ρ ≤ η/2 / √(1+B) := min_le_right _ _
  have hρ' : √((1+B)*ρ^2) < η := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hρ.le,mul_comm]
    exact ((le_div_iff₀ (by positivity)).mp hρ₃).trans_lt (half_lt_self hη)
  have hL : 0 ≤ L := by unfold L; positivity
  have hk : 0 < k := (lt_of_lt_of_le (by positivity : 0 < 1/w)
    (le_max_left _ (G/w))).trans_le (le_max_left _ _)
  refine ⟨ρ,L,k,hρ,hρ₂,hL,hk,?_⟩
  intro φ F W b K hs hφ hg hW hmin hcomp hpeak hlarge
  have hK := hk.trans_le hlarge
  have hlim : max (1/w) (G/w) ≤ K := (le_max_left _ _).trans hlarge
  have hlim' : 16*L / (ρ * √(1/3)) ≤ K := (le_max_right _ _).trans hlarge
  have hth : 16*L ≤ K*ρ*√(1/3) := by
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp hlim'
  have hw0 (y) := hw'.trans_le (hmin y)
  have hgw : G/w ≤ K := (le_max_right _ _).trans hlim
  have hkw (y) : 1 ≤ K * W y :=
    ((div_le_iff₀ hw').mp ((le_max_left _ _).trans hlim)).trans
      (mul_le_mul_of_nonneg_left (hmin y) hK.le)
  have hg' (x) := mvf_bound (hg x)
  have h1 := center_grad_bound hφ hW hw' hmin hG hg'
  have h2 := center_hess_bound hφ hW hw0 hpeak hK hA hkw (ha φ F b hs hg')
  have hnorm (x : M) (v : TangentSpace I₀ x) (hv : ‖v‖ ≤ ρ) :=
    normal_bounds hφ hW hw0 h1 h2 hgw hd'.le (hd x v (hv.trans hρ₁))
      (hcomp _ _ ((dist_riemannianExp_le (I:=I₀) x v).trans (hv.trans hρ₂)))
  refine ⟨?_,hth,hnorm⟩
  exact profile_max_of_bounds hφ hW hw0 hρ hK hC.le hL hb hth
    (fun x v hv => (hnorm x v hv).1) (fun x v hv => (hnorm x v hv).2)
    hpeak hc hi (hρ'.trans_le hηR) (fun t ht => hη' t ⟨ht.1,ht.2.trans hρ'.le⟩) hgain

set_option maxHeartbeats 3000000 in
/-- MA Lemma 3.1 for a family of smooth solutions, in intrinsic tangent
spaces. B and the quotient constant are fixed before the weight and the
gauge. The weight enters through a common positive lower bound and one
radius of factor-two comparison. -/
theorem profile_on_manifold (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (n : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ (θ : ℝ → ℝ) (R : ℝ), 0 < R → ContinuousOn θ (Ioi 0) → MonotoneOn θ (Ioc 0 R) →
      (∀ t ∈ Ioc 0 R, 0 ≤ θ t) → IntegrableOn (fun t => θ t / t) (Ioc 0 R) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t) →
    ∀ w r : ℝ, 0 < w → 0 < r →
    ∃ ρ L k : ℝ, 0 < ρ ∧ ρ ≤ r ∧ 0 ≤ L ∧ 0 < k ∧
    ∀ (φ F W : M → ℝ) (b K : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) → ContMDiff I₀ 𝓘(ℝ) ∞ W →
      (∀ x, w ≤ W x) → (∀ x y, dist x y ≤ r → W y ≤ 2 * W x) →
      IsGreatest (tangentPeaks (I:=I₀) φ W) K → k ≤ K →
      ProfileMaximum (I:=I₀) φ W θ K B ρ C L := by
  obtain ⟨B,C,hB,hC,_,H⟩ := profile_on_manifold_with_controls hJ hw hχ hm n hG
  refine ⟨B,C,hB,hC,?_⟩
  intro θ R hR hc hmo hn hi hgain w r hw' hr
  obtain ⟨ρ,L,k,hρ,hρ',hL,hk,h⟩ := H θ R hR hc hmo hn hi hgain w r hw' hr
  exact ⟨ρ,L,k,hρ,hρ',hL,hk,fun φ F W b K hs hφ hg hW hmin hcomp hpeak hlarge =>
    (h φ F W b K hs hφ hg hW hmin hcomp hpeak hlarge).1⟩

end MAKH.Profile
