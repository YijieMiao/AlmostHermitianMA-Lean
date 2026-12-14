module

public import MAKH.Circle
public import MAKH.TorusNorms

@[expose] public section

/-! Proposition 5.1 on a fixed standard product, including the sharpening
needed for the necessity direction of Corollary 5.2. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.Flat

variable {n : ℕ} {Ω : ℝ → ℝ} {r₀ K T : ℝ}

theorem torus_controlled (hn : 2 ≤ n) (hr : 0 < r₀)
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
          |φ N p| ≤ C ∧ gradSize (φ N) p ≤ √((n:ℝ) * C^2)) ∧
      Tendsto (fun N => hessSup (φ N)) atTop atTop := by
  let κ := min K (T - n)
  have hk' : 0 < κ := lt_min hk (sub_pos.mpr ht)
  obtain ⟨v,C,hC,hv,hdiv⟩ := exists_circle_example hr hm hq hz hd hk'
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨fun N => singleLift i (v N), fun N => density i (v N), C,hC,
    fun N => ?_,hess_tendsto (fun N => (hv N).1) hdiv i⟩
  obtain ⟨hu,hs,he⟩ := hv N
  refine ⟨single_smooth hu i,density_smooth hu (fun z => (he z).2.1) i,
    by rw [single_range,hs],fun p => ?_⟩
  let z := rep2 (p i)
  let B := planeB (lift2 (v N)) z
  have hz' : wrap z = p i := wrap_rep2 _
  have hb : |B| ≤ 1/2 := (he z).2.1
  have hb' : |B| ≤ κ := (he z).2.2.1
  have hp : 0 < 1+B := by linarith [(abs_le.mp hb).1]
  rw [omega_single hu i p hz']
  refine ⟨?_,?_,?_,rank_bounds i hb,?_,?_,?_,?_,?_⟩
  · change exterior (torusPair (relativeEntries i B)) ^ n =
      Real.exp (Real.log (1+B) + 0) • (exterior (torusPair (fun _ : Fin n => 1))) ^ n
    rw [add_zero,Real.exp_log hp,exterior_pair,exterior_pair]
    exact torusRankOne_pow i B
  · intro X Y
    rw [exterior_pair,torusForm_eval]
  · intro X hX
    apply torusPair_pos _ hX
    intro j
    unfold relativeEntries
    split
    · exact hp
    · exact zero_lt_one
  · intro q hpq
    have hf := dist_factor_le p q i
    have h := (he z).2.2.2.2.2 (rep2 (q i))
    rw [hz',wrap_rep2] at h
    exact (h (hf.trans hpq)).trans
      (hm ⟨dist_nonneg,hf.trans hpq⟩ ⟨dist_nonneg.trans hf,hpq⟩ hf)
  · exact ((he z).2.2.2.2.1).trans (min_le_left _ _)
  · rw [trace_rank]
    exact (le_sub_iff_add_le'.mp ((le_abs_self B).trans (hb'.trans (min_le_right _ _))))
  · have h := (le_add_of_nonneg_right (norm_nonneg _)).trans (he z).1
    simpa only [singleLift,lift2,Function.comp_apply,hz'] using h
  · exact gradSize_bound hu i (fun w =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (he w).1) p

theorem torus_example (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (_hc : ContinuousOn Ω (Icc 0 r₀))
    (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ φ F : ℕ → Torus n → ℝ,
      (∀ N, ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (φ N) ∧
        ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (F N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ p, exterior (omega (φ N) p) ^ n =
          Real.exp (F N p + 0) • (exterior (background (n := n))) ^ n ∧
          (∀ X : Cover n, X ≠ 0 → 0 < omega (φ N) p X (complexJ n X)) ∧
          (∀ X : Cover n, (1/2:ℝ) * background X (complexJ n X) ≤ omega (φ N) p X (complexJ n X) ∧
            omega (φ N) p X (complexJ n X) ≤ (3/2:ℝ) * background X (complexJ n X)) ∧
          ∀ q, flatDist p q ≤ r₀ → |F N p - F N q| ≤ Ω (flatDist p q)) ∧
      BddAbove (range (fun N => sSup (range fun p => |F N p|) +
        (sSup (range fun p => |φ N p|) + sSup (range (gradSize (φ N)))))) ∧
      Tendsto (fun N => hessSup (φ N)) atTop atTop :=
  by
  obtain ⟨φ,F,C,_,hv,hdiv⟩ :=
    torus_controlled hn hr hm hq hz hd zero_lt_one (lt_add_one (n:ℝ))
  refine ⟨φ,F,fun N => ?_,?_,hdiv⟩
  · obtain ⟨ha,hb,hs,he⟩ := hv N
    refine ⟨ha,hb,hs,fun p => ?_⟩
    obtain ⟨h1,_,h2,h3,h4,_⟩ := he p
    exact ⟨h1,h2,h3,h4⟩
  · refine ⟨1 + (C + √((n:ℝ) * C^2)),?_⟩
    rintro _ ⟨N,rfl⟩
    have h := (hv N).2.2.2
    refine add_le_add (csSup_le (range_nonempty _) ?_)
      (add_le_add (csSup_le (range_nonempty _) ?_) (csSup_le (range_nonempty _) ?_))
    · rintro _ ⟨p,rfl⟩
      exact (h p).2.2.2.2.2.1
    · rintro _ ⟨p,rfl⟩
      exact (h p).2.2.2.2.2.2.2.1
    · rintro _ ⟨p,rfl⟩
      exact (h p).2.2.2.2.2.2.2.2

/-- The necessity implication for all normalized smooth solutions, with
arbitrary normalizing constant and fixed K,T. -/
theorem dini_necessary (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hk : 0 < K) (ht : (n : ℝ) < T)
    (hbound : ∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ F → sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → hessSup φ ≤ C) :
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) := by
  by_contra hd
  obtain ⟨C,hC⟩ := hbound
  obtain ⟨φ,F,_,_,hv,hdiv⟩ := torus_controlled hn hr hm hq hz hd hk ht
  obtain ⟨N,hN⟩ := (hdiv.eventually (eventually_gt_atTop C)).exists
  obtain ⟨ha,hb,hs,he⟩ := hv N
  exact hN.not_ge (hC (φ N) (F N) 0 ha hb hs (fun p => (he p).1)
    (fun p => (he p).2.2.1) (fun p => (he p).2.2.2.2.2.1)
    (fun p => (he p).2.2.2.2.1) (fun p => (he p).2.2.2.2.2.2.1))

end MAKH.Flat
