module

public import MAKH.QuotientResult
public import MAKH.QuotientCeiling

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
open Manifold TauCeti.Manifold MAKH.GeoPath
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M]
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

/-- Uniform bound on the optimal slope, provided it is attained and
positive. The interval of validity of the density estimate and that of
the differentiable branch of the cost may be different. -/
theorem quotient_round (hdim : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S R d C : ℝ} {Ψ ψ Z η : ℝ → ℝ},
    0 < R → 0 < S → 0 < d →
    MonotoneOn Ψ (Ici 0) → (∀ r, 0 < r → 0 < Ψ r) → Ψ 0 = 0 →
    (∀ r ∈ Ioo 0 S, Ψ r = ψ r) → (∀ r ∈ Ioo 0 S, d*r ≤ Ψ r) →
    (∀ r ∈ Ioo 0 S, ContDiffAt ℝ 2 ψ r) → (∀ r ∈ Ioo 0 R, 0 ≤ Z r) →
    SmallScale Z η (P ψ) (Q ψ) n (2*K+2) (upper K C) →
    ∃ H : ℝ, 0 < H ∧
    ∀ {χ : TwoField E M} {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ},
    solution n hw hχ φ F b₀ → HasDensity hw n φ f →
    (∀ x, -C ≤ φ x ∧ φ x ≤ 0) →
    (∀ x y, dist x y < R → Real.log (f x)-Real.log (f y) ≤ Z (dist x y)) →
    (∀ x y, dist x y < R → φ y-φ x ≤ η (dist x y)) →
    let L := optimalSlope φ (weight K φ) Ψ
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    L ≤ H ∧ ∀ x y, |φ x-φ y| ≤ H*Ψ (dist x y) := by
  obtain ⟨K,R₀,hK,hR₀,_,hcmp⟩ := quotient_comparison hdim hj hw hg i
  refine ⟨K,hK,?_⟩
  intro S R d C Ψ ψ Z η hR hS hd hΨ hp h₀ he hlo hs hZ hsmall
  obtain ⟨H,hH,h⟩ := quotient_ceiling (X:=M) hK (lt_min hR hR₀) hS hd
    (Real.exp_pos (Φ K (-C))) (upper_pos hK C).le C hΨ hp h₀ hlo hsmall
  refine ⟨H,hH,?_⟩
  intro χ hχ φ F f b₀ hsol hf hC hlog hη L hL hgreat
  refine h φ (weight K φ) (weight_bounds hK hC)
    (fun x y => by linarith only [(hC x).1,(hC y).2])
    (fun x y hxy => hη x y (hxy.trans_le (min_le_left _ _))) hL hgreat ?_
  intro x y hxy hq r D p q hr hrS hp₀ hp₁ hp₂ hD hsm hE
  have hr₀ := dist_pos.mpr hxy
  obtain ⟨hrR,hrR₀⟩ := lt_min_iff.mp hr
  obtain ⟨hl,hu,_⟩ := hcmp hsol hf hp he hL hgreat hq hr₀ hrR₀ hrS (hs _ ⟨hr₀,hrS⟩)
    hp₀ hp₁ hp₂ (hC x).1 (hC x).2 (hlog x y hrR) hD hsm (hZ _ ⟨hr₀,hrR⟩) hE
  exact le_of_add_le_add_left (hl.trans hu)

end MAKH.TwoPoint
