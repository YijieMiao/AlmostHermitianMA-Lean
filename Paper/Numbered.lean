module
public import Paper.FrontA
public import Paper.EffectiveC1
public import MAKH.PaperHolder
public import MAKH.PaperTrace
public import MAKH.TorusOperator
public import MAKH.CTWLowerNormalize

/-! Main results in the numbering of the eight-section manuscript.
The ordinary Dini condition is displayed as integrability on (0,r₀].
The chart norms and trace are those of the accompanying analytic modules. -/
@[expose] public section
noncomputable section
open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.Numbered

section Global
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {A R K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000


/-- Global estimates and classical solvability, including uniqueness against
continuous viscosity solutions and a common modulus on compact chart sets. -/
theorem theorem_1_1 (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R)) :
    (∃ C : ℝ, 0 < C ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        ReferenceBounds J ωg χ C u ∧
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖) ∧
    ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
      ∀ S : Set V, IsCompact S → S ⊆ e.target →
      ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S,
          ‖Jet.d2 (u ∘ e.symm) x - Jet.d2 (u ∘ e.symm) y‖ ≤ m (dist x y) :=
  AB.Front.theorem_A_compactness hd (by omega) hJ hw hχ hg hA hR hΩ hnn (dini_one.mpr hi)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] in
/-- Removing a constant preserves the equation. Thus exclusion of normalized
solutions also excludes every classical candidate, for every constant b. -/
theorem no_solution_without_normalization
    (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) {F : M → ℝ}
    (hne : ¬ ∃ v c, solution n hw hχ v F c) :
    ¬ ∃ (v : M → ℝ) (c : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 v ∧
      ∀ p, realWedge (potentialForm v (inFrame J) (atCenter ωg) p)
        (potentialForm_skew v _ _ p (center_skew hw p)) ^ n =
        Real.exp (F p + c) • realWedge (atCenter χ p) (center_skew hχ p) ^ n := by
  rintro ⟨v,c,hv,he⟩
  obtain ⟨a,_,hs⟩ := CTW.normalize_equation_two hd hJ hw hχ hv he
  exact hne ⟨fun p => v p - a,c,hs⟩

/-- All three characterizations on the given manifold. A single sequence
at each prescribed centre gives the trace divergence, the uniform C¹
bound, uniform convergence of the data and failure of classical solvability
for the limiting datum, even without supremum normalization. -/
theorem theorem_1_2
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀)) :
    (IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) ↔ ∃ T : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) ∧
    (IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) ↔ ∃ H : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      hessianSup (E:=V) u ≤ H) ∧
    (IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) ↔ ∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) ∧
    (¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) → ∀ o : M, ∃ (U A : ℕ → M → ℝ) (b : ℝ)
      (τ : ℕ → M → ℝ) (F : M → ℝ) (H : ℝ),
      (∀ i, solution n hw hχ (U i) (A i) b ∧ ContMDiff I₀ 𝓘(ℝ) ∞ (U i) ∧
        ContMDiff I₀ 𝓘(ℝ) ∞ (A i) ∧ (∀ x, |A i x| ≤ K) ∧ IsDataModulus (A i) Ω r₀ ∧
        TraceDensity n hw hχ (U i) (τ i)) ∧
      (∀ i, (⨆ x, |U i x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) (U i) x‖) ≤ H) ∧
      TendstoUniformly A F atTop ∧ (∀ x, |F x| ≤ K) ∧ IsDataModulus F Ω r₀ ∧
      Tendsto (fun i => τ i o) atTop atTop ∧
      (¬ ∃ v c, solution n hw hχ v F c) ∧
      ¬ ∃ (v : M → ℝ) (c : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 v ∧
        ∀ p, realWedge (potentialForm v (inFrame J) (atCenter ωg) p)
          (potentialForm_skew v _ _ p (center_skew hw p)) ^ n =
          Real.exp (F p + c) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := AB.Front.theorem_B_compactness hd hn hJ hw hχ hg hK hr hm hc hz hΩ
  refine ⟨dini_one.symm.trans h₁,dini_one.symm.trans h₂,dini_one.symm.trans h₃,?_⟩
  intro hbad o
  obtain ⟨U,A,b,τ,F,H,_,hU,hH,hu,hF,hmod,hdiv,_,_,hne⟩ :=
    AB.theorem_B_nonDini_at_center hd hn hJ hw hχ hg hK hr hm hc hz hΩ
      (fun h => hbad (dini_one.mp h)) o
  refine ⟨U,A,b,τ,F,H+H,?_,?_,hu,hF,hmod,hdiv,hne,
    no_solution_without_normalization hd hJ hw hχ hne⟩
  · intro i
    obtain ⟨⟨h₀,h₁,h₂,h₃,h₄⟩,h₅⟩ := hU i
    exact ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  · intro i
    exact add_le_add
      (ciSup_le fun x => (le_add_of_nonneg_right (norm_nonneg (mfderiv I₀ 𝓘(ℝ) (U i) x))).trans (hH i x))
      (ciSup_le fun x => (le_add_of_nonneg_left (abs_nonneg (U i x))).trans (hH i x))

end Global

section Holder
open MAKH.PaperOne
variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000



/-- The cover is fixed before the Hölder exponent and the data bound.
The estimate includes normalized viscosity solutions. -/
theorem corollary_1_4 (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun a : s ↦ a.val
    let K := fun a : s ↦ closedBall (chartAt V a.val a.val) (r a.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ α K_F : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, DataBound F α K_F →
      (∃! w : (M → ℝ) × ℝ, solution n hw hχ w.1 F w.2) ∧
      ∀ (u : M → ℝ) (b : ℝ), solution n hw hχ u F b ∨ viscosity n hw hχ u F b →
        solution n hw hχ u F b ∧ |b| + chartHolder p K e α u ≤ C ∧
        ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C :=
  PaperOne.theorem_1_1 hd hn hJ hw hχ hg

end Holder

section Trace
open Module
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]

/-- Prescribed trace. The reverse estimate in the last clause has a
purely geometric constant, independent of the family. -/
theorem theorem_1_5_forward (hd : finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    (∀ (R A T : ℝ) (Ω : ℝ → ℝ), IntegrableOn (fun t => Ω t / t) (Ioc 0 R) →
      (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C) ∧
      ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ K : Set V, IsCompact K → K ⊆ e.target →
        ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
        ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
          solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
          IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
          ∀ x ∈ K, ∀ y ∈ K,
          ‖Jet.d2 (φ ∘ e.symm) x - Jet.d2 (φ ∘ e.symm) y‖ ≤ m (dist x y)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H → ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → hessianSup (E:=V) φ ≤ H →
      ∃! τ, TraceDensity n hw hχ φ τ ∧ ContMDiff I₀ 𝓘(ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
        IsGreatest (range τ) (⨆ x, τ x) ∧ (⨆ x, τ x) ≤ C*(1+H)) := by
  obtain ⟨hf,hc⟩ := PaperOne.theorem_1_3_prescribed_trace hd hn hJ hw hχ hg
  exact ⟨fun R A T Ω hi => hf R A T Ω (dini_one.mpr hi),hc⟩

end Trace

section Torus
open MAKH.Flat
variable {n : ℕ} {Ω : ℝ → ℝ} {r₀ K T : ℝ}

/-- The fixed flat product, with a prescribed trace cap strictly above n. -/
theorem theorem_1_5_iff (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hk : 0 < K) (ht : (n : ℝ) < T) :
    (∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → torusOperatorSup φ ≤ C) ↔
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) :=
  Flat.prescribed_trace_operator_iff hn hr hm hq hz hk ht

/-- The counterexamples have b = 0, the asserted two-sided form bounds,
a common first-derivative bound, and diverging real Hessian operator norms. -/
theorem theorem_1_5_nonDini (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) (hk : 0 < K) (ht : (n : ℝ) < T) :
    ∃ (φ F : ℕ → Torus n → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N, ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (φ N) ∧
        ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (F N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ p, exterior (omega (φ N) p) ^ n =
          Real.exp (F N p + 0) • (exterior (background (n := n))) ^ n ∧
          (∀ X Y, wedgeEval ![X,Y] (exterior (omega (φ N) p)) = omega (φ N) p X Y) ∧
          (∀ X : Cover n, X ≠ 0 → 0 < omega (φ N) p X (complexJ n X)) ∧
          (∀ X : Cover n, (1/2:ℝ) * background X (complexJ n X) ≤ omega (φ N) p X (complexJ n X) ∧
            omega (φ N) p X (complexJ n X) ≤ (3/2:ℝ) * background X (complexJ n X)) ∧
          (∀ q, flatDist p q ≤ r₀ → |F N p - F N q| ≤ Ω (flatDist p q)) ∧
          |F N p| ≤ K ∧ trace (omega (φ N) p) ≤ T ∧
          |φ N p| ≤ C ∧ gradSize (φ N) p ≤ √((n : ℝ) * C ^ 2)) ∧
      Tendsto (fun N => torusOperatorSup (φ N)) atTop atTop :=
  Flat.torus_controlled_operator hn hr hm hq hz hd hk ht

end Torus
end MAKH.Numbered
