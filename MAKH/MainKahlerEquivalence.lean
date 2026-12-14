module

public import MAKH.MainKahlerMeasure

@[expose] public section
open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}



variable [MeasurableSpace E] [BorelSpace E] {u φ F : M → ℝ} {b : ℝ}

/-- The three descriptions have the same normalized solution. The
integral fixing the total mass is required only of the log-density.
The potential atlas mentions no solution or regularization. -/
theorem kahler_measure (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) (ha : PotentialAtlas J ωg)
    (hm : KahlerMass.Balanced hd hJ hw F) (hmod : IsDataModulus F Ω R)
    (hi : DiniAt Ω R (1/2)) :
    ∃ φ : M → ℝ, solution n hw hw φ F 0 ∧ BoundedBT n J ωg φ F ∧
      (∀ v c, solution n hw hw v F c ↔ v = φ ∧ c = 0) ∧
      (∀ v c, viscosity n hw hw v F c → v = φ ∧ c = 0) ∧
      ∀ v, (BoundedBT n J ωg v F ∧ sSup (Set.range v) = 0) ↔ v = φ := by
  have hF := (Mollify.uniform_of_modulus hmod).continuous
  obtain ⟨A,hA⟩ := isCompact_univ.bddAbove_image hF.abs.continuousOn
  have hbound (x : M) : |F x| ≤ A := hA ⟨x,mem_univ _,rfl⟩
  have hnn := (abs_nonneg _).trans (hbound (Classical.arbitrary M))
  obtain ⟨⟨_,_,hex,_⟩,_⟩ := root_dini hd hn hJ hw hw hg hnn hmod.1 hmod.2.2.2.1 hmod.2.2.1 hi
  obtain ⟨φ,b,hs,he,hv⟩ := hex F hbound hmod
  have hint := KahlerMass.nijenhuis_zero_of_constant (J:=J) (by
    intro p z hz
    obtain ⟨r,hr,_,j,hj,_⟩ := ha p z hz
    exact ⟨j,Filter.eventually_of_mem (closedBall_mem_nhds z hr) hj⟩)
  have hb := KahlerMass.b_eq_zero hd hn hJ hint hw hg hcl hF hs hm
  subst b
  have hbt := (boundedBT_iff hJ hw hF).mpr (boundedWeak_of_solution hd hJ hw ha hs)
  refine ⟨φ,hs,hbt,fun v c ↦ ⟨he v c,?_⟩,hv,fun v ↦ ⟨?_,?_⟩⟩
  · rintro ⟨rfl,rfl⟩
    exact hs
  · rintro ⟨h,hz⟩
    exact (kahler_identify hd hn hJ hw hg hcl hF hm hs ((boundedBT_iff hJ hw hF).mp h) hz).1
  · rintro rfl
    exact ⟨hbt,hs.2.1⟩

end MAKH.PaperOne
