module
public import DiniEndpoint.ABAUXWeight
public import DiniEndpoint.ABManifold
public import MAKH.OrbitTransportPoint
/-!
# The top real eigenvalue and the weighted maximum

The two suprema are taken on actual unit tangent vectors. The signed
eigenvalue controls the norm through positivity of the deformed form.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M]
  {n p : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v F : M → ℝ} {P K κ A C : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

def topScale (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (u : M → ℝ) := 1 + sSup (hessianValues (I:=𝓘(ℝ,E)) u (fun _ => 1))

def maximum (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (p : ℕ) (K P κ A C : ℝ) (v : M → ℝ) :=
  max (1/4) (sSup {a : ℝ | ∃ (x : M) (X : TangentSpace 𝓘(ℝ,E) x), ‖X‖ = 1 ∧
    score p K v (phase E P κ A C v) x X = a})

variable [NeZero (finrank ℝ E)]

theorem top_attained (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    (∃ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 ∧ hessian I₀ u x X X = topScale E u - 1) ∧
    (∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 → hessian I₀ u x X X ≤ topScale E u - 1) := by
  let W : M → ℝ := fun _ => 1
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := contMDiff_const
  have hw (x) : 0 < W x := one_pos
  obtain ⟨q,hq⟩ := tangent_peak_exists hu hW hw
  rw [← hessianValues_eq hu hW hw] at hq
  have he : topScale E u - 1 = q := by
    unfold topScale
    rw [add_sub_cancel_left]
    exact hq.csSup_eq
  rw [he]
  obtain ⟨x,X,hX,heq⟩ := hq.1
  refine ⟨⟨x,X,hX,by simpa [W] using heq⟩,?_⟩
  intro y Y hY
  exact hq.2 (show hessian I₀ u y Y Y ∈ hessianValues (I:=I₀) u W from
    ⟨y,Y,hY,by simp [W]⟩)

theorem top_controls_hessian (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u F : M → ℝ) (G : ℝ), LogVolume n hw u F → 0 ≤ G →
      (∀ y, ‖mvfderiv I₀ u y‖ ≤ G) → hessianSup (E:=E) u ≤ topScale E u + 1 + G*H := by
  obtain ⟨H,hH,hraw⟩ := uniform_raw J hJ
  refine ⟨H,hH,?_⟩
  intro u F G hu hG hgrad
  have htop := (top_attained hu.1).2
  obtain ⟨x,X,hX,habs⟩ := hessianSup_attained hu.1
  have hjx : ‖J x X‖ = 1 := by
    rw [← hX]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hJ.2,map_neg,
      hw.2.1,neg_neg]
  have he := Orbit.form_diagonal hJ hg (hu.1.of_le (by simp)) x X
  have hpos := hu.2.1 x X (show X ≠ 0 from norm_pos_iff.mp (show 0 < ‖X‖ by rw [hX]; exact one_pos))
  have hd : mvfderiv I₀ u x (raw J x X X) ≤ G*H := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((mvfderiv I₀ u x).le_opNorm _).trans
      (mul_le_mul (hgrad x) (by simpa only [hX,mul_one] using hraw x X X) (norm_nonneg _) hG)
  rw [hX] at he
  rw [← habs]
  exact abs_le.mpr ⟨by linarith only [he,hpos,hd,htop _ _ hjx],
    by linarith only [htop x X hX,mul_nonneg hG hH]⟩

theorem max_attained (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (p : ℕ) (K P κ A C : ℝ) :
    let q := phase E P κ A C v
    let m := maximum E p K P κ A C v
    1/4 ≤ m ∧ (∀ x (X : TangentSpace I₀ x), ‖X‖ = 1 → score p K v q x X ≤ m) ∧
      (1/4 < m → ∃ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 ∧ score p K v q x X = m) := by
  intro q m
  obtain ⟨x,X,_,hX,_,hmax⟩ := test_maximum hv hv.continuous (phase_continuous hv P κ A C)
    (continuous_const (y:=(0:ℝ))) (ρ:=0) le_rfl p K 0
  have hs (y) (Y : TangentSpace I₀ y) (hY : ‖Y‖ = 1) :
      score p K v q y Y ≤ score p K v q x X := by
    simpa only [test,zero_mul,add_zero] using hmax y Y 0 hY (by simp)
  have htop : IsGreatest {a : ℝ | ∃ (z : M) (Z : TangentSpace I₀ z), ‖Z‖ = 1 ∧
      score p K v q z Z = a} (score p K v q x X) := by
    refine ⟨⟨x,X,hX,rfl⟩,?_⟩
    rintro _ ⟨y,Y,hY,rfl⟩
    exact hs y Y hY
  have he : m = max (1/4) (score p K v q x X) := congrArg (max (1/4)) htop.csSup_eq
  rw [he]
  refine ⟨le_max_left _ _,fun y Y hY => (hs y Y hY).trans (le_max_right _ _),?_⟩
  intro hh
  exact ⟨x,X,hX,(max_eq_right (lt_of_not_ge (fun h => hh.not_ge (max_le le_rfl h))).le).symm⟩

end MAKH.AB.Auxiliary
