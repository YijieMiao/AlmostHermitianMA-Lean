module

public import MAKH.TwoPointGradient
public import MAKH.TwoPointRounds
public import MAKH.AbpTheorem
public import MAKH.AlmostRatio
public import MAKH.CTWZeroIntrinsic

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

def HasDensity (hw : IsPositiveForm j ωg) (n : ℕ) (φ f : M → ℝ) : Prop :=
  ∀ x, 0 < f x ∧
    realWedge (potentialForm φ (inFrame j) (atCenter ωg) x)
      (potentialForm_skew φ _ _ x (center_skew hw x)) ^ n =
         f x • realWedge (atCenter ωg x) (center_skew hw x) ^ n

/-- This is precisely where geometric contact information is required.
There is no bound on either derivative of φ in this hypothesis. -/
def JetProvider (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (i : Fin n) (K R : ℝ) : Prop :=
  ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
    ∀ (f : M → ℝ), HasDensity hw n φ f →
      ∀ C : ℝ, (∀ x, -C ≤ φ x ∧ φ x ≤ 0) → LocalJets i K C R φ f

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]

/-- Conditional form of the Hölder and gradient assertions of Proposition 2.3.
The potentials and both backgrounds are those of the original equation.
The two constants are uniform in the potential, the datum and its normalization. -/
theorem estimates_of_local_jets (hd : finrank ℝ E = 2*n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    {i : Fin n} {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hR' : R ≤ 1)
    (hgeom : JetProvider hw hχ i K R)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (A : ℝ) :
    (∃ H : ℝ, 0 < H ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ∀ x y, |φ x - φ y| ≤ H * √(dist x y)) ∧
    (DiniAt Ω R 1 → ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x y, |φ x - φ y| ≤ G * dist x y) ∧
        ∀ x, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ) φ x‖ ≤ G) := by
  obtain ⟨C,_,hc⟩ := potential_bounds hd hj hw hχ A
  obtain ⟨B,hB,hf⟩ := density_modulus hd hj hw hχ
  obtain ⟨η,hηn,_,_,hη,ho⟩ := Abp.lemma_2_1 hd hj hw hχ A
  have hΩn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ Ω r := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hn _ ⟨hr.1,hr.2.le⟩
  have hη' : ∀ᶠ r in 𝓝[>] 0, 0 ≤ η r := Eventually.of_forall hηn
  have prepare (φ F : M → ℝ) (b : ℝ) (hs : solution n hw hχ φ F b)
      (hF : ∀ x, |F x| ≤ A) (hmod : IsDataModulus F Ω R) :
      ∃ f : M → ℝ, Data i K C B R Ω η φ f := by
    obtain ⟨f,hvol,he⟩ := hf φ F b hs
    have hb := hc φ F b hs hF
    refine ⟨f,hs.1.continuous,hb,?_,?_,hgeom φ F b hs f hvol C hb⟩
    · intro x y hxy
      exact (le_abs_self _).trans (he Ω R hmod.2.2.2.2.2.2 x y hxy.le)
    · intro x y _
      rw [dist_comm]
      exact (le_abs_self _).trans (ho φ F b hs hF y x)
  constructor
  · obtain ⟨H,hH,h⟩ := holder (X:=M) i hK hB hR hR' hΩ hη hΩn hη' C
    refine ⟨H,hH,?_⟩
    intro φ F b hs hF hmod
    obtain ⟨f,hdata⟩ := prepare φ F b hs hF hmod
    exact h φ f hdata
  · intro hi
    obtain ⟨L,hL,h⟩ := lipschitz (X:=M) i hK hB hR hR' hΩ hη hn hη' hm hi C
    obtain ⟨G,_,hg⟩ := gradient_from_lipschitz (M:=M) (E:=E)
    refine ⟨max L (L*G),lt_max_of_lt_left hL,?_⟩
    intro φ F b hs hF hmod
    obtain ⟨f,hdata⟩ := prepare φ F b hs hF hmod
    have hLip := h φ f hdata
    exact ⟨fun x y => (hLip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
      fun x => (hg φ L hL.le (hs.1.mdifferentiable (by decide)) hLip x).trans (le_max_right _ _)⟩

end MAKH.TwoPoint
