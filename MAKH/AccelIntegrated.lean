module
public import MAKH.AccelDifferential
public import MAKH.AccelAverage
public import MAKH.AccelQ
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

open MeasureTheory MAKH.Profile
open MAKH.Paired (law_int ae_segment endpointB endpoint_cont)
local notation "S₀" => MAKH.Paired.segment
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

theorem second_cont (x : M) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {V H : ℝ → TangentSpace I₀ x} (hv : ContinuousOn V S₀) (hh : ContinuousOn H S₀) :
    ContinuousOn (fun z => deriv (deriv (φ ∘ endpoint x X P (V z) (H z))) 0) S₀ := by
  obtain ⟨δ,hδ,hf⟩ := OrbitCenter.uniform_frames (I:=I₀) (M:=M)
  obtain ⟨F,hF⟩ := hf x
  let A := deriv (gauge x F X P) 0
  let D := deriv (deriv (gauge x F X P)) 0
  let Y := fun z => tilt A (V z) (H z)
  let J := fun z => extra A D (V z) (H z)
  let U := OrbitCenter.endpoint φ F
  have hy : ContinuousOn Y S₀ := hh.add (A.continuous.comp_continuousOn hv)
  have hj : ContinuousOn J S₀ := (D.continuous.comp_continuousOn hv).add
    (continuousOn_const.smul (A.continuous.comp_continuousOn hh))
  have ht z (_hz : z ∈ S₀) : ContDiffAt ℝ 2 U (0,V z) :=
    (OrbitCenter.endpoint_smooth hF hφ _ (by simpa using hδ) _).of_le (by simp)
  have he : ContinuousOn (endpointB U V X Y) S₀ := endpoint_cont hv ht X X hy hy
  have hd : ContinuousOn (fun z => fderiv ℝ U (0,V z)) S₀ := fun z hz =>
    ((ht z hz).continuousAt_fderiv (by decide)).comp_continuousWithinAt
      (f:=fun t => ((0:TangentSpace I₀ x),V t)) ((continuousOn_const.prodMk hv) z hz)
  have h : ContinuousOn (fun z => endpointB U V X Y z + fderiv ℝ U (0,V z) (0,J z)) S₀ := he.add (hd.clm_apply (continuousOn_const.prodMk hj))
  exact h.congr fun z _ => (endpoint_second x hF hδ hp hφ (V z) (H z)).deriv

set_option maxHeartbeats 1700000 in
/-- Integrated error of replacing the actual second derivative by the
Levi-Civita Hessian on the actual endpoint velocity. All constants are
chosen before the centre, potential, profile and comparison fields. -/
theorem integrated {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
      ∀ V H : ℝ → TangentSpace I₀ x, ContinuousOn V S₀ → ContinuousOn H S₀ →
      (∫ z, V z ∂intervalLaw) = 0 →
      ∀ a b : ℝ, 0 ≤ a → a < ρ → 0 ≤ b → b ≤ B →
      (∀ z ∈ S₀, ‖V z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      ∀ P, Radial (x:=x) X P →
      ∀ S : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (V z) t),
      (∀ z ∈ S₀, Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x (V z)) (S z)) →
      (∀ z ∈ S₀, ∀ W, S z 0 W = W) →
      (∀ W, ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (V z) 1,S z 1 W⟩ :
        TangentBundle I₀ M)) S₀) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∀ L : ℝ, 0 ≤ L →
      (∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
        |hessian I₀ φ y U W| ≤ L*‖U‖*‖W‖) →
      let y := fun z => endpoint x X P (V z) (H z)
      let R := fun z => deriv (deriv (φ ∘ y z)) 0
      let T := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (V z) 1)
        (curveVelocity I₀ (y z) 0) (curveVelocity I₀ (y z) 0)
      ContinuousOn R S₀ ∧ ContinuousOn T S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,T z ∂intervalLaw| ≤
        ‖mvfderiv I₀ φ x‖*(K*(a+b)*a) + L*a*(K*a) := by
  obtain ⟨ρ,K,hρ,hK,hh⟩ := averaged (E:=E) (M:=M) hB
  refine ⟨ρ,K,hρ,hK,?_⟩
  intro x X hX V H hv hH hm a b ha ha' hb hb' hva hhb P hp S hS h0 hS' φ hφ L hL hℓ y R T
  obtain ⟨D,_,hd⟩ := hh x X hX
  obtain ⟨Z,hZ,hz,_,hs⟩ := hd V H hv hH hm a b ha ha' hb hb' hva hhb P hp S hS h0 hS'
  have hφ' : ContMDiff I₀ 𝓘(ℝ) 2 φ := hφ.of_le (by simp)
  obtain ⟨g,hg,hg'⟩ := dphi_family x hφ' hv hS h0 hS' hL hva hℓ ha
  have hR : ContinuousOn R S₀ := second_cont x hp hφ hv hH
  have he (z) (h : z ∈ S₀) : T z = R z - g z (Z z) := by
    obtain ⟨hc,he⟩ := endpoint_smooth x hp (V z) (H z)
    let q := maximalGeodesic I₀ M x (V z) 1
    let U := curveVelocity I₀ (y z) 0
    have haux {w : M} (Y A : TangentSpace I₀ w) (hw : w = q)
        (hY : Y = U) (hA : S z 1 (Z z) = A) :
        hessian I₀ φ w Y Y + mvfderiv I₀ φ w A =
          T z + mvfderiv I₀ φ q (S z 1 (Z z)) := by
      unfold T
      rw [hw,hY,← hA]
    have h₁ : R z = T z + mvfderiv I₀ φ q (S z 1 (Z z)) :=
      (scalar_acceleration hφ' hc).trans (haux _ _ he rfl (hz z h).1)
    rw [h₁,(hg' z h).2,add_sub_cancel_right]
  have hT : ContinuousOn T S₀ := (hR.sub (hg.clm_apply hZ)).congr he
  refine ⟨hR,hT,?_⟩
  have hi : (∫ z,T z ∂intervalLaw) = (∫ z,R z ∂intervalLaw) -
      ∫ z,g z (Z z) ∂intervalLaw := by
    rw [← integral_sub (law_int hR) (law_int (hg.clm_apply hZ))]
    exact integral_congr_ae (ae_segment.mono he)
  rw [hi,sub_sub_cancel]
  exact hs g _ _ hg (mul_nonneg hL ha) (fun z h => (hg' z h).1)

end MAKH.Accel
