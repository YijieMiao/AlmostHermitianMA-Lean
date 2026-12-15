module
public import Paper.BTDefinition
public import Paper.LocalPotential
public import Geometry.KahlerVolume
public import Geometry.KahlerMean

/-! Corollary 7.3. The manifold has holomorphic coordinates and a closed
positive fundamental form. Local potentials, decreasing regularizations and
the identification of the two constructions of the local product are proved
before applying the comparison theorem. -/
@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Chart Bundle Set Filter Topology Metric
open MAKH.Riemannian MAKH.Strong
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne
section Covers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {R : ℝ} {Ω : ℝ → ℝ} {u F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

def RecursiveSolution (n : ℕ) (a : PotentialCover J ωg) (u F : M → ℝ) : Prop :=
  UpperSemicontinuous u ∧ (∃ B : ℝ, ∀ x, |u x| ≤ B) ∧
    ∀ x, BT.LineSubmean (a x).j ((a x).lift u) (ball (a x).z (a x).r) ∧
      ∃ v : Fin n → E, BT.SpansComplex (a x).j v ∧
        BT.RecursiveProduct (a x).j v (a x).z ((a x).r/2) ((a x).lift u)
          (BT.weightedVolume (a x).z ((a x).r/2) ((a x).rhs F v))

theorem recursive_iff_bounded (a : PotentialCover J ωg) (hJ : IsComplexField J) :
    RecursiveSolution n a u F ↔ BoundedProduct n a hJ u F := by
  have chart (x : M) (hu : UpperSemicontinuous u) (hb : ∃ B : ℝ, ∀ y, |u y| ≤ B)
      (hs : BT.LineSubmean (a x).j ((a x).lift u) (ball (a x).z (a x).r)) (v : Fin n → E) :
      BT.RecursiveProduct (a x).j v (a x).z ((a x).r/2) ((a x).lift u)
        (BT.weightedVolume (a x).z ((a x).r/2) ((a x).rhs F v)) ↔
      (a x).product hJ hu hb hs v = BT.weightedVolume (a x).z ((a x).r/2) ((a x).rhs F v) := by
    let c := a x
    have hr := half_pos c.opening.1
    have hs' := half_lt_self c.opening.1
    obtain ⟨D,hD⟩ := c.bounded hb
    have bu : BT.BallBound c.z (c.r/2) (c.lift u) :=
      ⟨D,fun y hy => hD y (closedBall_subset_closedBall (hs'.trans c.opening.2).le hy)⟩
    rw [← BT.represents_iff_recursive (c.square hJ) v hr (c.decreasing hJ hu hb hs hr hs') bu]
    have h := c.product_spec hJ hu hb hs v
    exact ⟨(c.unique_product hJ hu hb hs v hr hs').unique h, fun e => e ▸ h⟩
  constructor
  · rintro ⟨hu,hb,ha⟩
    refine ⟨hu,hb,fun x => ?_⟩
    obtain ⟨hs,v,hv,he⟩ := ha x
    exact ⟨hs,v,hv,(chart x hu hb hs v).mp he⟩
  · rintro ⟨hu,hb,ha⟩
    refine ⟨hu,hb,fun x => ?_⟩
    obtain ⟨hs,v,hv,he⟩ := ha x
    exact ⟨hs,v,hv,(chart x hu hb hs v).mpr he⟩

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]

theorem corollary_7_3 (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    (hol : ∀ x : M, ∃ p : M, x ∈ (chartAt E p).source ∧
      ∃ j : E →L[ℝ] E, ∀ᶠ y in 𝓝 (extChartAt I₀ p x), inFrame J p y = j)
    (hmod : IsDataModulus F Ω R) (hi : DiniAt Ω R 1)
    (hm : KahlerMass.normalizedIntegral hd hJ hw (fun x => Real.exp (F x)) = 1) :
    Nonempty (PotentialCover J ωg) ∧ ∃ φ : M → ℝ, solution n hw hw φ F 0 ∧
      (∀ v b, solution n hw hw v F b ↔ v = φ ∧ b = 0) ∧
      (∀ v b, viscosity n hw hw v F b → v = φ ∧ b = 0) ∧
      ∀ u, ((∃ a : PotentialCover J ωg, RecursiveSolution n a u F) ∧
        sSup (Set.range u) = 0) ↔ u = φ := by
  obtain ⟨a⟩ := LocalPotential.cover_of_holomorphic hd hJ hw hcl hol
  have hmass := (KahlerMass.balanced_iff_unit hd hn hJ hw F).mpr hm
  obtain ⟨φ,hφ,_,he,hv,hu⟩ := kahler_product_dini hd hn a hJ hw hg hcl hmod hi hmass
  refine ⟨⟨a⟩,φ,hφ,he,hv,fun u => ⟨?_,?_⟩⟩
  · rintro ⟨⟨b,hb⟩,hnorm⟩
    exact (hu u).mp ⟨(kahler_product_change_cover hd hn b a hJ hw hg hcl hmod hi hmass
      hnorm).mp ((recursive_iff_bounded b hJ).mp hb),hnorm⟩
  · intro e
    obtain ⟨hb,hnorm⟩ := (hu u).mpr e
    exact ⟨⟨a,(recursive_iff_bounded a hJ).mpr hb⟩,hnorm⟩
end Covers

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- Supremum normalization. -/
theorem corollary_7_3_holder (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.normalizedIntegral hd hJ hw (fun x => Real.exp (F x)) = 1 →
      ∀ u : M → ℝ, (∃ a : PotentialCover J ωg, RecursiveSolution n a u F) → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_cover_holder hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,fun F hf hhold hm u hu hnorm ↦ ?_⟩
  obtain ⟨a,ha⟩ := hu
  have hb := (recursive_iff_bounded a hJ).mp ha
  have hbalance := (KahlerMass.balanced_iff_unit hd hn hJ hw F).mpr hm
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  exact hsol F hf hhold hbalance u (hb.cover hw hc) hnorm

/-- Mean normalization with any Borel probability measure. -/
theorem corollary_7_3_holder_mean (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.normalizedIntegral hd hJ hw (fun x => Real.exp (F x)) = 1 →
      ∀ u : M → ℝ, (∃ a : PotentialCover J ωg, RecursiveSolution n a u F) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        (∫ y, u y ∂μ) = 0 →
        MeanSolution μ n hw hw u F 0 ∧
        (∀ v c, MeanSolution μ n hw hw v F c → v = u ∧ c = 0) ∧
        chartHolder p K e α u ≤ 2*C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_cover_holder_mean hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,?_⟩
  intro F hf hhold hm u hu μ hμ hmean
  obtain ⟨a,ha⟩ := hu
  have hb := (recursive_iff_bounded a hJ).mp ha
  have hbalance := (KahlerMass.balanced_iff_unit hd hn hJ hw F).mpr hm
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  have hr' := hsol F hf hhold hbalance u (hb.cover hw hc) μ
  simpa only [hmean,sub_zero] using hr'

end MAKH.PaperOne
