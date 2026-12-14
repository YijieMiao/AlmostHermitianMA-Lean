module

public import MAKH.GeoPathParallelLip
public import MAKH.TwoPointAlign
public import MAKH.MaxBasePairs

@[expose] public section

noncomputable section

open MAKH.AH MAKH.Intrinsic MAKH.GeoPath Bundle Module Set Filter Topology
open scoped Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

local notation "I₀" => 𝓘(ℝ,E)

/-- The two matched radial unitary frames and both drift estimates are
consequences of compact smooth almost Hermitian geometry. -/
theorem aligned_frames (hd : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) : ∃ H : ℝ, 0 ≤ H ∧ AlignedFrames j ωg i H 1 := by
  obtain ⟨C,hC,hj'⟩ := parallel_map_change (E:=E)
    (fun x X ↦ j x X) (smoothPair_j j hj)
  obtain ⟨D,hD,hD'⟩ := parallel_map_change (E:=E)
    (fun x X ↦ raw j x X X) (smoothPair_raw j hj)
  obtain ⟨B,hB,hB'⟩ := uniform_raw j hj
  let H := max (13^(n+1)*C) (max D B)
  have h₁ : 13^(n+1)*C ≤ H := le_max_left _ _
  have h₂ : D ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : B ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H,hB.trans h₃,?_⟩
  intro x y _ _ U e he ht
  obtain ⟨r,P,hxy,hn,hP,h0,h1,_⟩ := ht
  have hclose := hj' hxy hn hP h0 h1
  obtain ⟨ex,ey,hx,hy,hgx,hgy,hx',hy',hdist,hu⟩ :=
    aligned_pair hd hj hw hg i x y U e he hC.le hclose
  refine ⟨ex,ey,hx,hy,hgx,hgy,hx',hy',hdist,?_,?_,?_⟩
  · exact fun Y hY ↦ (hu Y hY).trans (mul_le_mul_of_nonneg_right h₁ dist_nonneg)
  · intro X Y
    exact (hB' x X Y).trans (by gcongr)
  · intro Y hY
    have hv := hD' hxy hn hP h0 h1 (U.symm Y) ((U.symm.norm_map Y).trans_le hY)
    rw [U.apply_symm_apply] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg)

/-- Global Hölder bound and Dini gradient estimate for the almost Hermitian
Monge–Ampère equation. The constants are chosen before the potential,
the datum and the additive normalization of the equation. -/
theorem global_estimates [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (A : ℝ) :
    (∃ H : ℝ, 0 < H ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ∀ x y, |φ x - φ y| ≤ H * √(dist x y)) ∧
    (DiniAt Ω R 1 → ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x y, |φ x - φ y| ≤ G * dist x y) ∧
        ∀ x, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ) φ x‖ ≤ G) := by
  obtain ⟨H,hH,hF⟩ := aligned_frames hd hj hw hg (⟨0,hn⟩ : Fin n)
  exact estimates_of_aligned_frames hd hj hw hχ zero_lt_one hH hF hR hR' hm hΩ₀ hΩ A

/-- The ordinary Dini assertion of the modulus theorem. The scalar
normalization bound and the two suprema share a single uniform constant.
All modulus shape conditions are read directly from IsDataModulus. -/
theorem dini_c1 [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (R A : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      |b| + (⨆ x, |φ x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖) ≤ C := by
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  · obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
    obtain ⟨_,hg'⟩ := global_estimates hd hn hj hw hχ hg hR hR'
      (hm.mono Ioc_subset_Icc_self) (fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)) hΩ A
    obtain ⟨G,hG,hgrad⟩ := hg' hi
    obtain ⟨B,hB,hzero⟩ := uniform_zero_order hd hj hw hχ A
    refine ⟨B+B+G,by positivity,?_⟩
    intro φ F b hs hF hmod
    obtain ⟨hb,hφ⟩ := hzero φ F b hs hF
    refine add_le_add (add_le_add hb (ciSup_le ?_))
      (ciSup_le (hgrad φ F b hs hF hmod).2)
    intro x
    exact abs_le.mpr ⟨(hφ x).1.1,(hφ x).1.2.trans hB.le⟩
  · exact ⟨1,zero_lt_one,fun _ F _ _ _ hmod ↦ (hex ⟨F,hmod⟩).elim⟩

end MAKH.TwoPoint
