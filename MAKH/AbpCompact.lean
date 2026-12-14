module

public import MAKH.AbpEnergy
public import MAKH.AbpModulus
public import MAKH.CTWZeroAtlas

@[expose] public section

/-!
# The common modulus for all normalized solutions

We first use a common C⁰ estimate as in the manuscript. The final result
also obtains the C⁰ estimate from a Green formula for the fixed background.
No estimates for any derivatives of the potentials or densities are inputs.
-/

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong MAKH.CTW Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} {ν : Measure M}

theorem relative_abp_volume [IsFiniteMeasure ν] (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) (K K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : M → ℝ) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      (∀ y, -K₀ ≤ φ y) → (∀ y, -K₀ ≤ v y) →
      (∀ y, |φ y-v y| ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂ν) := by
  obtain ⟨W,C,hC,hW,_,hstab⟩ := relative_abp μ hd hJ hw hχ K K₀ hK
  obtain ⟨D,hD,hvol⟩ := integral_atlas_le μ hν W hW
  refine ⟨C*D,by positivity,fun φ v F G b c hφ hv hF hG ha hb y ↦ ?_⟩
  let f : C(M,ℝ) := ⟨φ,hφ.1.continuous⟩
  let g : C(M,ℝ) := ⟨v,hv.1.continuous⟩
  have hn : |φ y - v y| ≤ ‖f-g‖ := by
    rw [← Real.norm_eq_abs]
    exact (f-g).norm_coe_le_norm y
  rw [mul_assoc]
  exact ((pow_le_pow_left₀ (abs_nonneg _) hn _).trans
    (hstab f g F G b c hφ hv hF hG ha hb)).trans
      (mul_le_mul_of_nonneg_left (hvol _ (f.continuous.sub g.continuous).abs
        (fun _ ↦ abs_nonneg _)) hC.le)

include μ in
theorem modulus_of_c0 (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K K₀ : ℝ) (hK : 0 ≤ K₀)
    (hC : ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
      ∀ y, |φ y| ≤ K₀) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
        ∀ x y, |φ x - φ y| ≤ θ (dist x y) := by
  let ι := {q : (M → ℝ) × (M → ℝ) × ℝ //
    solution n hw hχ q.1 q.2.1 q.2.2 ∧ ∀ y, |q.2.1 y| ≤ K}
  let u : ι → C(M,ℝ) := fun q ↦ ⟨q.1.1,q.2.1.1.continuous⟩
  let F := fun q : ι ↦ q.1.2.1
  let b := fun q : ι ↦ q.1.2.2
  have hu (q : ι) : solution n hw hχ (u q) (F q) (b q) := q.2.1
  have hb (q : ι) := hC _ _ _ (hu q) q.2.2
  have hD (p : M) (R : ℝ) (hr : 0 < R)
      (hs : closedBall (chartAt E p p) R ⊆ (chartAt E p).target) :
      ∃ C : ℝ, ∀ q : ι, (∫ x in closedBall (chartAt E p p) R,
        ‖fderiv ℝ (localPotential E (u q) p) x‖ ∂μ) ≤ C := by
    let s := (extChartAt 𝓘(ℝ,E) p).target
    have he : s = (chartAt E p).target := by simp [s,mfld_simps]
    have ho : IsOpen s := he.symm ▸ (chartAt E p).open_target
    obtain ⟨C,h⟩ := chart_energy μ K₀ hr ho (he.symm ▸ hs) (inFrameForm ωg p)
      (J := inFrame J p) (fun _ hx ↦ (ho.contDiffOn_iff.mp (hJ.1 p) hx).of_le (by simp))
      (fun _ hx ↦ frame_square hJ p hx) (hw.1 p).continuousOn
    refine ⟨C,fun q ↦ h _ ?_ (fun _ _ ↦ hb q _) (fun _ hx ↦ local_positive hJ (hu q) p hx)⟩
    exact fun _ hx ↦ (chartAt E p).open_target.contDiffOn_iff.mp
      (potential_smoothOn (hu q).1 p (Subset.refl _)) (he ▸ hx)
  obtain ⟨_,θ,hθ,hm,h₀,ht,h⟩ := common_modulus μ hd hJ hw hχ hu (fun q ↦ q.2.2) hK hb hD
  exact ⟨θ,hθ,hm,h₀,ht,fun φ G c hφ hG ↦ h ⟨(φ,G,c),hφ,hG⟩⟩

/-- MA Lemma 2.1 subject to linear Green theory for the fixed background. -/
theorem modulus_of_green [IsProbabilityMeasure ν] (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) {w : M → ℝ} (hc : Continuous w)
    {G : M → M → ℝ} (hg : GreenRepresentation n hw ν w G) {A B : ℝ}
    (hi : ∀ x, Integrable (G x) ν) (ha : ∀ x, ∀ᵐ y ∂ν, -A ≤ G x y)
    (hb : ∀ x, (∫ y, |G x y| ∂ν) ≤ B) (K : ℝ) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
        ∀ x y, |φ x - φ y| ≤ θ (dist x y) := by
  obtain ⟨C,hC,h⟩ := c0_of_green μ hd hJ hw hχ hν hc hg hi ha hb K
  refine modulus_of_c0 μ hd hJ hw hχ K C hC.le fun φ F b hφ hF y ↦ ?_
  exact abs_le.mpr ⟨(h _ _ _ hφ hF y).1,(h _ _ _ hφ hF y).2.trans hC.le⟩

end MAKH.Abp
