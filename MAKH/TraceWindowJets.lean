module

public import MAKH.TraceWindowGlobal
public import MAKH.TraceWindowModulus
public import MAKH.TraceForwardCompare
public import MAKH.GeoPathGlobal

@[expose] public section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {p : ι → M} {K : ι → Set V}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- Convert the intrinsic derivative bounds to one jet bound on the whole
fixed finite cover. No derivative bound on the chart boundary is assumed. -/
theorem jets_of_covariant (hK : CoordinateCover p K) (C G H : ℝ) (hG : 0 ≤ G) :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |φ x| ≤ C) → (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) →
      hessianSup (E:=V) φ ≤ H →
      ∀ a, ∀ x ∈ K a, JetBound B (localPotential V φ (p a)) x := by
  have ht (a) : K a ⊆ (extChartAt I₀ (p a)).target := by
    simpa [mfld_simps] using hK.2.2.1 a
  choose L B D hL hB hD hc using fun a =>
    TraceForward.compare_jets (p a) (hK.1 a) (ht a) hG
  let Q := fun a => max (L a) (B a * (1+H))
  obtain ⟨P,hP⟩ := (Set.finite_range Q).bddAbove
  refine ⟨max 1 (max C P), lt_max_of_lt_left one_pos, ?_⟩
  intro φ hs hφ hg hH a z hz
  have hQ : Q a ≤ max 1 (max C P) :=
    (hP (mem_range_self a)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hl,hb,_⟩ := hc a φ hs hg z hz
  refine ⟨?_,hl.trans ((le_max_left _ _).trans hQ),hb.trans ?_⟩
  · rw [Real.norm_eq_abs]
    exact (hφ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right hH 1) (hB a).le).trans
      ((le_max_right _ _).trans hQ)

variable [ConnectedSpace M]

/-- The same chart bound applies to every normalized solution with a
fixed Dini modulus, provided its intrinsic Hessian is at most H. -/
theorem jets_of_dini (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K) (R A H : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      hessianSup (E:=V) φ ≤ H →
      ∀ a, ∀ x ∈ K a, JetBound B (localPotential V φ (p a)) x := by
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  · obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
    obtain ⟨_,hg'⟩ := global_estimates hd hn hJ hw hχ hg hR hR'
      (hm.mono Ioc_subset_Icc_self) (fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)) hΩ A
    obtain ⟨G,hG,hgrad⟩ := hg' hi
    obtain ⟨C,hC,hzero⟩ := potential_bounds hd hJ hw hχ A
    obtain ⟨B,hB,hjet⟩ := jets_of_covariant hK C G H hG.le
    refine ⟨B,hB,?_⟩
    intro φ F b hs hφ hF hm
    refine hjet φ hφ ?_ (hgrad φ F b hs hF hm).2
    intro x
    obtain ⟨hl,hu⟩ := hzero φ F b hs hF x
    exact abs_le.mpr ⟨hl,hu.trans hC.le⟩
  exact ⟨1,one_pos,fun _ F _ _ _ _ hm => (hex ⟨F,hm⟩).elim⟩

end MAKH.Frozen
