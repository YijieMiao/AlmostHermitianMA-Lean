module

public import MAKH.SectionTwoEnergy
public import MAKH.SectionTwoRellich

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000

variable [ConnectedSpace M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
open SobolevH1

/-- The very same subsequence is Cauchy for L¹(dV) and the uniform
norm. Each member may have a different right hand side. -/
theorem solution_subsequence (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (K : ℝ) (u : ℕ → C^∞⟮I₀,M; ℝ⟯) (F : ℕ → M → ℝ) (b : ℕ → ℝ)
    (hu : ∀ i, solution n hw hχ (u i) (F i) (b i)) (hF : ∀ i x, |F i x| ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      CauchySeq (fun i => ContinuousMap.toLp 1 dV ℝ (u (σ i) : C(M,ℝ))) ∧
      CauchySeq (fun i => (u (σ i) : C(M,ℝ))) := by
  obtain ⟨B,_,hb⟩ := h1_bound hd hj hw hχ hg K
  obtain ⟨σ,hσ,hs⟩ := rellich_smooth u (B:=B) (fun i => hb _ _ _ (hu i) (hF i))
  obtain ⟨A,hA,ha⟩ := estimate_2_3_riemannian hd hj hw hχ K
  refine ⟨σ,hσ,hs,uniform_cauchy_of_L1 dV _ (Nat.succ_pos (2*n)) hA ?_ hs⟩
  exact fun i j => ha _ _ _ _ _ _ (hu (σ i)) (hu (σ j)) (hF (σ i)) (hF (σ j))

/-- The route of MA lines 429–445, using the actual global Sobolev norm
and Riemannian volume throughout. -/
theorem modulus_via_h1 (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) (K : ℝ) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ : C^∞⟮I₀,M; ℝ⟯) (F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
        (∀ y, |F y| ≤ K) → ∀ x y, |φ x - φ y| ≤ θ (dist x y) := by
  let ι := {q : C^∞⟮I₀,M; ℝ⟯ × (M → ℝ) × ℝ //
    solution n hw hχ q.1 q.2.1 q.2.2 ∧ ∀ y, |q.2.1 y| ≤ K}
  let u := fun i : ι => (i.val.1 : C(M,ℝ))
  obtain ⟨A,hA,ha⟩ := estimate_2_3_riemannian hd hj hw hχ K
  have hstab (i j : ι) : ‖u i-u j‖^(2*n+1) ≤ A * ∫ x, |u i x-u j x| ∂dV :=
    ha (u i) (u j) _ _ _ _ i.property.1 j.property.1 i.property.2 j.property.2
  have hseq (s : ℕ → ι) : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      CauchySeq (fun k => ContinuousMap.toLp 1 dV ℝ (u (s (σ k)))) := by
    obtain ⟨σ,hσ,hc,_⟩ := solution_subsequence hd hj hw hχ hg K
      (fun i => (s i).val.1) (fun i => (s i).val.2.1) (fun i => (s i).val.2.2)
      (fun i => (s i).property.1) (fun i => (s i).property.2)
    exact ⟨σ,hσ,hc⟩
  obtain ⟨_,θ,h₁,h₂,h₃,h₄,h₅⟩ := common_modulus_of_L1_subseq dV u (Nat.succ_pos (2*n))
    hA hstab hseq
  exact ⟨θ,h₁,h₂,h₃,h₄,fun φ F b hs hF => h₅ ⟨⟨φ,F,b⟩,hs,hF⟩⟩

end MAKH.Abp
