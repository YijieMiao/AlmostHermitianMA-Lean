module

public import MAKH.TraceWindowCompletion

@[expose] public section
open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {p : ι → M} {K : ι → Set V}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

omit [IsRiemannianManifold I₀ M] [CompactSpace M] [ConnectedSpace M] in
/-- Pullback estimate on one compact chart set. The upper bound on the
coordinate Hessian and gradient is needed only on its interior. -/
theorem covariant_of_chart (q : M) (S : Set V) (hs : IsCompact S)
    (ht : S ⊆ (chartAt V q).target) {B : ℝ} (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ φ : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 φ →
      ∀ z ∈ interior S, JetBound B (localPotential V φ q) z →
      ∀ X : TangentSpace I₀ ((extChartAt I₀ q).symm z), ‖X‖ = 1 →
        |TauCeti.Manifold.hessian I₀ φ ((extChartAt I₀ q).symm z) X X| ≤ H := by
  have ht' : S ⊆ (extChartAt I₀ q).target := by simpa [mfld_simps] using ht
  obtain ⟨C,hC,hb⟩ := TraceForward.chart_bounds q hs ht'
  refine ⟨B*C*C + B*(C*C*C), by positivity, ?_⟩
  rintro φ hφ z hz ⟨_,h₁,h₂⟩ X hX
  have h := ht' (interior_subset hz)
  obtain ⟨Y,rfl⟩ := (chartTangent_invertible q h).surjective X
  obtain ⟨hΓ,_,hw⟩ := hb z (interior_subset hz)
  have hy := hw Y hX
  let u := localPotential V φ q
  let Γ := Chart.christoffel (chartMetric q) z
  rw [← TraceForward.chart_hessian hφ q h,Chart.realHessian]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact (((Jet.d2 u z) Y).le_opNorm _).trans
      (mul_le_mul (((Jet.d2 u z).le_opNorm Y).trans
        (mul_le_mul h₂ hy (norm_nonneg _) hB)) hy (norm_nonneg _) (by positivity))
  · rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ u z).le_opNorm _).trans (mul_le_mul h₁ ?_ (norm_nonneg _) hB)
    exact ((Γ Y).le_opNorm _).trans
      (mul_le_mul ((Γ.le_opNorm Y).trans (mul_le_mul hΓ hy (norm_nonneg _) hC.le))
        hy (norm_nonneg _) (by positivity))

omit [IsRiemannianManifold I₀ M] [CompactSpace M] [ConnectedSpace M] in
/-- The limit of the smooth approximants is only C². This direction
does not require the smooth attainment lemma for the Hessian norm. -/
theorem covariant_of_jets (hK : CoordinateCover p K) {B : ℝ} (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 < H ∧ ∀ φ : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 φ →
      (∀ a, ∀ z ∈ interior (K a), JetBound B (localPotential V φ (p a)) z) →
      ∀ x (X Y : TangentSpace I₀ x), |TauCeti.Manifold.hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖ := by
  choose L _ hL using fun a => covariant_of_chart (p a) (K a) (hK.1 a) (hK.2.2.1 a) hB
  obtain ⟨C,hC⟩ := (Set.finite_range L).bddAbove
  have hH : 0 < max 1 C := lt_max_of_lt_left one_pos
  refine ⟨_,hH,?_⟩
  intro φ hφ hb x
  apply (norm_hessian_iff hH.le).mp
  apply norm_hessian_of_diagonal hφ hH.le
  obtain ⟨a,ha,hz⟩ := hK.2.2.2 x
  have h := hL a φ hφ _ hz (hb a _ hz)
  have he : (extChartAt I₀ (p a)).symm (chartAt V (p a) x) = x :=
    (chartAt V (p a)).left_inv ha
  rw [he] at h
  exact fun X hX => (h X hX).trans ((hC (mem_range_self a)).trans (le_max_right _ _))

end MAKH.Frozen
