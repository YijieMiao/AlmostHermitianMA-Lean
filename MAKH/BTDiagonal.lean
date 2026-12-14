module

public import MAKH.BTArray

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {a : ℕ → E → ℝ} {w : ℕ → ℕ → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A decreasing diagonal regularization can be required to use
arbitrarily late rows and an arbitrary tail in each selected row.
A vanishing positive constant shift enforces exact monotonicity. -/
theorem diagonal_decreases
    (hw : ∀ j, DecreasesTo J z R (a j) (w j))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => a j x))
    (ht : ∀ x ∈ closedBall z R, Tendsto (fun j => a j x) atTop (𝓝 (u x)))
    (hp : DecreasingPSH J z R u) {P : ℕ → ℕ → Prop}
    (hP : ∀ N : ℕ, ∃ j ≥ N, ∀ᶠ k in atTop, P j k) :
    ∃ τ : ℕ → ℕ × ℕ, (∀ i, P (τ i).1 (τ i).2) ∧
      DecreasesTo J z R u (fun i x => w (τ i).1 (τ i).2 x + (1/2:ℝ)^(i+1)) := by
  obtain ⟨v,hv⟩ := hp
  let K := closedBall z R
  let W (p : ℕ × ℕ) := w p.1 p.2
  have hc (p : ℕ × ℕ) : ContinuousOn (W p) K :=
    fun x hx => ((hw p.1).1 p.2 x hx).1.continuousAt.continuousWithinAt
  have hl (p : ℕ × ℕ) (x : E) (hx : x ∈ K) : u x ≤ W p x := by
    have hu : u x ≤ a p.1 x :=
      le_of_tendsto (ht x hx) ((eventually_ge_atTop p.1).mono fun _ h => ha x hx h)
    exact hu.trans (le_of_tendsto ((hw p.1).2.2 x hx)
      ((eventually_ge_atTop p.2).mono fun _ h => (hw p.1).2.1 x hx h))
  let δ (i : ℕ) := (1/2:ℝ)^i
  have hδ (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have hstep (i : ℕ) (p : ℕ × ℕ) : ∃ t : ℕ × ℕ, P t.1 t.2 ∧
      (∀ x ∈ K, W t x + δ (i+1) ≤ W p x + δ i) ∧
      ∀ x ∈ K, W t x + δ (i+1) ≤ v i x + δ i := by
    have hvc : ContinuousOn (v i) K :=
      fun x hx => (hv.1 i x hx).1.continuousAt.continuousWithinAt
    have hvl (x : E) (hx : x ∈ K) : u x ≤ v i x :=
      le_of_tendsto (hv.2.2 x hx) ((eventually_ge_atTop i).mono fun _ h => hv.2.1 x hx h)
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((array_below hw ha ht (hc p) (hl p) (hδ (i+1))).and
        (array_below hw ha ht hvc hvl (hδ (i+1))))
    obtain ⟨j,hj,hj'⟩ := hP N
    obtain ⟨k,hk,hk₁,hk₂⟩ := (hj'.and ((hN j hj).1.and (hN j hj).2)).exists
    have he : δ (i+1) = δ i / 2 := by simp [δ,pow_succ,div_eq_mul_inv,mul_comm]
    refine ⟨⟨j,k⟩,hk,fun x hx => ?_,fun x hx => ?_⟩
    · change w j k x + _ ≤ _
      linarith only [hk₁ x hx,he]
    · change w j k x + _ ≤ _
      linarith only [hk₂ x hx,he]
  choose step hstep using hstep
  let ρ : ℕ → ℕ × ℕ := Nat.rec (0,0) step
  refine ⟨fun i => ρ (i+1),fun i => (hstep i (ρ i)).1,?_,?_,?_⟩
  · exact fun i => ((hw (ρ (i+1)).1).1 (ρ (i+1)).2).add_const _
  · exact fun x hx => antitone_nat_of_succ_le fun i => (hstep (i+1) (ρ (i+1))).2.1 x hx
  · intro x hx
    have hd : Tendsto δ atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hv' := (hv.2.2 x hx).add hd
    rw [add_zero] at hv'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv'
      (fun i => (hl (ρ (i+1)) x hx).trans (le_add_of_nonneg_right (hδ _).le))
      (fun i => (hstep i (ρ i)).2.2 x hx)

end MAKH.BT
