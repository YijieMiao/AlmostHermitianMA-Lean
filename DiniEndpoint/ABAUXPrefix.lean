module
public import DiniEndpoint.ABAUXPathGain
/-!
# The dyadic induction with the cumulative Dini loss
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

theorem prefix_control {m d e : ℕ → ℝ} (h0 : m 0+1 ≤ H-1)
    (hn : ∀ j, 1/4 ≤ m j) (hd : ∀ j, 0 ≤ d j) (he : ∀ j, 0 ≤ e j)
    (hsmall : ∑ j ∈ Finset.range N, e j < 1)
    (hstep : ∀ j < N, m (j-1) ≤ H-1 → m j ≤ H-1 →
      max (m (j-1)) (m j) + e j ≤ H-1 → 1/4 < m (j+1) → m (j+1)+d j ≤ m j+e j) :
    ∀ j < N, 1/4 < m (j+1) → m (j+1)+d j ≤ m j+e j := by
  let b := fun i => m 0 + ∑ j ∈ Finset.range i, e j
  have hm : Monotone b := fun _ _ h => add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => he i))
  have hN : b N ≤ H-1 := (add_le_add le_rfl hsmall.le).trans h0
  have hb : ∀ j ≤ N, (∀ i ≤ j, m i ≤ b i) ∧
      (∀ i < j, 1/4 < m (i+1) → m (i+1)+d i ≤ m i+e i) := by
    intro j
    induction j with
    | zero => simp [b]
    | succ j ih =>
      intro hj
      obtain ⟨h,h'⟩ := ih (by omega)
      have h1 := (h (j-1) (by omega)).trans (hm (Nat.sub_le j 1))
      have h2 := h j le_rfl
      have h3 := (hm (show j ≤ N by omega)).trans hN
      have heq : b j+e j = b (j+1) := by simp [b,Finset.sum_range_succ,add_assoc]
      have hs := hstep j hj (h1.trans h3) (h2.trans h3)
        ((add_le_add (max_le h1 h2) le_rfl).trans
          (heq.le.trans ((hm hj).trans hN)))
      constructor
      · intro i hi
        rcases eq_or_lt_of_le hi with rfl|hi
        · rw [← heq]
          rcases le_or_gt (m (j+1)) (1/4) with hlo|hhi
          · exact ((hlo.trans (hn j)).trans h2).trans (le_add_of_nonneg_right (he j))
          exact (le_add_of_nonneg_right (hd j)).trans
            ((hs hhi).trans (add_le_add h2 le_rfl))
        exact h i (by omega)
      · intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
        · exact hs
        exact h' i hi
  exact (hb N le_rfl).2

theorem path_induction {data : ℝ → M → ℝ}
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hdrop : PathDecrease n hw p κ A C H B c₁ C₁ δ)
    (hp : 0 < p) (hk : κ ∈ Icc 0 1) (hA : 0 ≤ A) (hH : 2 ≤ H)
    (hinit : initialBound p A C+2 ≤ H) (hc : 0 < c₁) (hc' : 0 ≤ C₁) (hB : 1 ≤ B)
    (ho : Original E o P K C) (hi : LogVolume n hw o F) (hδ : P/K ≤ δ)
    (hΩ : CommonModulus Ω R) (hT : 0 < T) (hR : T ≤ R^2) (ht : T ≤ 1)
    (hf : Regularized E F Ω T B data) (hV : Chain n hw o data T N V)
    (hfirst : ScaleData E F F (2*B) (time T N 1) (mu Ω (time T N 1)))
    (hb : ∀ i < N, cost Ω (P/K) (time T N (i+1)) ≤ δ)
    (hsmall : C₁*(∑ i ∈ Finset.range N, cost Ω (P/K) (time T N (i+1))) < 1) :
    ∀ j < N,
      let t := time T N (j+1)
      let Y := fun i => maximum E p K P κ A C (V i)
      1/4 < Y (j+1) → Y (j+1)+c₁*(t/(P/K)) ≤ Y j+C₁*cost Ω (P/K) t := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  let Y := fun i => maximum E p K P κ A C (V i)
  have h₀ : Y 0+1 ≤ H-1 := by
    unfold Y
    rw [hV.initial]
    linarith only [(initial_maximum ho p hA hk).2,hinit]
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  have htime (i) : time T N i ∈ Ioc 0 (R^2) := ⟨time_pos hT _ _,(time_le hT _ _).trans hR⟩
  have hmu (i) := mu_pos hΩ.positive hΩ.nonnegative (htime i)
  have hβ (i) : 0 ≤ cost Ω (P/K) (time T N (i+1)) := by
    unfold cost
    have := hmu (i+1)
    have := time_pos hT N (i+1)
    positivity
  rw [Finset.mul_sum] at hsmall
  refine prefix_control (d:=fun j => c₁*(time T N (j+1)/(P/K))) h₀
    (fun i => (max_attained (hV.smooth i) p K P κ A C).1)
    (fun _ => mul_nonneg hc.le (div_nonneg (time_pos hT _ _).le (div_pos hP hK).le))
    (fun i => mul_nonneg hc' (hβ i)) hsmall ?_
  intro j hj hprior hcur hcap
  let t := time T N (j+1)
  let a := time T N j
  have ha : 0 < a := time_pos hT _ _
  have hta : t = 2*a := time_double hj
  have hat : a ≤ t := by linarith only [ha,hta]
  have hpt := ha.trans_le hat
  have htT : t ≤ T := time_le hT _ _
  have hpre (i : ℕ) (hij : i ≤ j) (hb' : Y i ≤ H-1) :
      Preceding n hw o (V i) p P K κ A C H B t (mu Ω t) := by
    have hiN := hij.trans hj.le
    refine ⟨hV.has_log hi i hiN,?_,hb'⟩
    intro x
    have hle : time T N i ≤ t := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left
        (show i ≤ j+1 by omega) _)) hT.le
    have hm := mu_mono hΩ.positive hΩ.mono (htime i) (htime (j+1)) hle
    exact (hV.near hd hJ hi hT hΩ.positive hR hΩ.mono hΩ.nonnegative
      (zero_le_one.trans hB) hf.close i hiN x).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hle (by positivity)) hm (hmu i).le (by positivity))
  have hex : ∃ f₀, ScaleData E F f₀ (2*B) t (mu Ω t) ∧
      LogVolume n hw (V j) (fun x => f₀ x+(V j x-V (j-1) x)/a) := by
    cases j with
    | zero =>
      refine ⟨F,hfirst,?_⟩
      simp only [Nat.zero_sub,hV.initial,sub_self,zero_div,add_zero]
      exact hi
    | succ j =>
      exact ⟨data a,hf.scale hΩ (zero_le_one.trans hB) hR ha hat hta.le htT,hV.step j (by omega)⟩
  obtain ⟨f₀,hf₀,hstep⟩ := hex
  exact path_step hd hn hJ hg hdrop hp hk.1 hH hc ho hi hδ ha hat hta.le (htT.trans ht)
    (hmu (j+1)) rfl (hb j hj) hf₀ (hf.scale hΩ (zero_le_one.trans hB) hR hpt le_rfl
      (by linarith only [hpt]) htT) (hpre (j-1) (by omega) hprior)
    (hpre j le_rfl hcur) hstep (hV.step j hj) hcap

end MAKH.AB.Auxiliary
