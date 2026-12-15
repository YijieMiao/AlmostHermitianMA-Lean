module
public import DiniEndpoint.ABAUXPartition
public import DiniEndpoint.ABAUXChain
/-!
# Construction of the regularized dyadic chain

All constants and the maximal smoothing radius are fixed before the data
and the number of scales. The comparison uses only the actual oscillation
on pairs at distance at most the square root of the scale.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "I₀" => 𝓘(ℝ,E)

structure Regularized (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (F : M → ℝ) (Ω : ℝ → ℝ) (T C : ℝ) (f : ℝ → M → ℝ) : Prop where
  smooth : ∀ t ∈ Ioc 0 T, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (f t)
  close : ∀ t ∈ Ioc 0 T, ∀ y, |f t y-F y| ≤ C*mu Ω t
  gradient : ∀ t ∈ Ioc 0 T, ∀ y, √t*‖mvfderiv 𝓘(ℝ,E) (f t) y‖ ≤ C*mu Ω t
  hess : ∀ t ∈ Ioc 0 T, t * hessianSup (E:=E) (f t) ≤ C*mu Ω t

/-- Bounds for both jet orders in operator norm. -/
theorem regularize [Nonempty M] :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ F : M → ℝ, Continuous F →
      ∀ (Ω : ℝ → ℝ) (T : ℝ), T ≤ r^2 →
      (∀ s ∈ Ioc 0 (√T), ∀ y z, dist y z ≤ s → |F y-F z| ≤ Ω s) →
      ∃ f, Regularized E F Ω T C f := by
  classical
  obtain ⟨r,C,hr,hC,hreg⟩ := partition_average (M:=M) (E:=E)
  refine ⟨r,C,hr,hC,?_⟩
  intro F hF Ω T hT hosc
  have hp {t} (ht : t ∈ Ioc 0 T) : √t ∈ Ioc 0 (√T) :=
    ⟨Real.sqrt_pos.mpr ht.1,Real.sqrt_le_sqrt ht.2⟩
  have hn {t} (ht : t ∈ Ioc 0 T) : 0 ≤ mu Ω t := by
    let y := Classical.arbitrary M
    exact ((abs_nonneg _).trans (hosc _ (hp ht) y y (by rw [dist_self]; exact (hp ht).1.le))).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ht.1.le _))
  choose! f hf hb using fun t (ht : t ∈ Ioc 0 T) => hreg F hF (√t) (mu Ω t)
    ⟨(hp ht).1,Real.sqrt_le_iff.mpr ⟨hr.le,ht.2.trans hT⟩⟩ (hn ht)
    (fun y z hy => (hosc _ (hp ht) y z hy).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ht.1.le _)))
  refine ⟨f,hf,fun t ht y => (hb t ht y).1,?_,?_⟩
  · intro t ht y
    rw [mul_comm,← le_div_iff₀ (hp ht).1]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
      (div_nonneg (mul_nonneg (zero_le_one.trans hC) (hn ht)) (hp ht).1.le)
    intro X hX
    rw [Real.norm_eq_abs,le_div_iff₀ (hp ht).1,mul_comm]
    exact ((hb t ht y).2 X hX).1
  · intro t ht
    rw [mul_comm,← le_div_iff₀ ht.1]
    apply (hessianSup_le_iff_unit (hf t ht)
      (div_nonneg (mul_nonneg (zero_le_one.trans hC) (hn ht)) ht.1.le)).mpr
    intro y X hX
    rw [le_div_iff₀ ht.1,mul_comm]
    simpa only [Real.sq_sqrt ht.1.le] using ((hb t ht y).2 X hX).2

/-- A family with all the regularization, solvability, and C⁰ comparison
properties of the successive auxiliary equations in Section 3. -/
theorem regularized_chains [ConnectedSpace M]
    {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ u F : M → ℝ, LogVolume n hw u F →
      Continuous F → ∀ (Ω : ℝ → ℝ) (R T : ℝ), 0 < R → 0 < T → T ≤ r^2 → T ≤ R^2 →
      MonotoneOn Ω (Ioc 0 R) → (∀ t ∈ Ioc 0 R, 0 ≤ Ω t) →
      (∀ s ∈ Ioc 0 (√T), ∀ y z, dist y z ≤ s → |F y-F z| ≤ Ω s) →
      ∃ (f : ℝ → M → ℝ) (V : ℕ → ℕ → M → ℝ),
        Regularized E F Ω T C f ∧ (∀ N, Chain n hw u f T N (V N)) ∧
        (∀ N j, j ≤ N → ∀ x, |V N j x-u x| ≤ 2*C*time T N j*mu Ω (time T N j)) ∧
        TendstoUniformly (fun N => V N 1) u atTop := by
  obtain ⟨r,C,hr,hC,hreg⟩ := regularize (M:=M) (E:=E)
  refine ⟨r,C,hr,hC,?_⟩
  intro u F hu hF Ω R T hR hT ht hl hm hnn hosc
  obtain ⟨f,hf⟩ := hreg F hF Ω T ht hosc
  choose V hV using chain_exists hd hn hJ hw hg hT hu.1 hf.smooth
  exact ⟨f,V,hf,hV,fun N => (hV N).near hd hJ hu hT hR hl hm hnn
    (zero_le_one.trans hC) hf.close,first_uniform hV hd hJ hu hT hR hl hm hnn
      (zero_le_one.trans hC) hf.close⟩

end MAKH.AB.Auxiliary
