module

public import MAKH.BTStrictLimit
public import MAKH.BTComparison
public import MAKH.BTWeakEquation
public import MAKH.BTSharedBarrier

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- For a common bounded limit, the Monge–Ampère integrals along two
decreasing sequences become indistinguishable on every interior test.
The common boundary collar permits exact mass comparisons. -/
theorem same_weak_limit (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hr : 0 < r) (hrR : r < R) {w b : ℕ → E → ℝ}
    (hw : DecreasesTo J z R u w) (hb : DecreasesTo J z R u b)
    {B : ℝ} (hB : 0 ≤ B)
    (hwb : ∀ j, ∀ x ∈ closedBall z R, |w j x| ≤ B)
    (hbb : ∀ j, ∀ x ∈ closedBall z R, |b j x| ≤ B)
    {g : E → ℝ} (hg : Continuous g) (hsup : tsupport g ⊆ closedBall z r) :
    Tendsto (fun j => (∫ x in closedBall z R, g x * density J v (w j) x) -
      ∫ x in closedBall z R, g x * density J v (b j) x) atTop (𝓝 0) := by
  let K := closedBall z R
  have hK : IsCompact K := isCompact_closedBall z R
  have hR := hr.trans hrR
  obtain ⟨β,_,hs⟩ := shared_barrier J v z hr hrR hB
  let A (a : E → ℝ) (ε : ℝ) (x : E) := softMax (a x+ε) (β x)
  let D (a : E → ℝ) := density J v (A a 0)
  let Good (a : E → ℝ) := SmoothPSH J a K ∧ ∀ x ∈ K, |a x| ≤ B
  have hwg (j : ℕ) : Good (w j) := ⟨hw.1 j,hwb j⟩
  have hbg (j : ℕ) : Good (b j) := ⟨hb.1 j,hbb j⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hps {a} (ha : Good a) : SmoothPSH J (A a 0) K := ((hs a ha.1 ha.2).1 0 h0).1
  have hcollar {a c} (ha : Good a) (hc : Good c) (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :
      ∀ᶠ x in 𝓝ˢ (sphere z R), A a ε x = A c 0 x := by
    filter_upwards [((hs a ha.1 ha.2).1 ε hε).2.1,((hs c hc.1 hc.2).1 0 h0).2.1] with x hx hy
    exact hx.trans hy.symm
  have hm {a c} (ha : Good a) (hc : Good c) (hle : ∀ x ∈ K, c x ≤ a x) :
      (∫ x in K, D a x) = ∫ x in K, D c x :=
    (mass_energy hJ v hR (hps ha) (hps hc)
      (fun x hx => softMax_mono (add_le_add_left (hle x hx) 0) le_rfl) (hcollar ha hc 0 h0)).1
  have hwm (j) : (∫ x in K, D (w j) x) = ∫ x in K, D (w 0) x :=
    (hm (hwg 0) (hwg j) (fun x hx => hw.2.1 x hx (Nat.zero_le j))).symm
  have hbm (j) : (∫ x in K, D (b j) x) = ∫ x in K, D (b 0) x :=
    (hm (hbg 0) (hbg j) (fun x hx => hb.2.1 x hx (Nat.zero_le j))).symm
  have hwd (j) : ContinuousOn (D (w j)) K := (hps (hwg j)).continuousOn v
  have hbd (j) : ContinuousOn (D (b j)) K := (hps (hbg j)).continuousOn v
  have hwp (j) : ∀ x ∈ K, 0 ≤ D (w j) x := (hps (hwg j)).nonneg hJ v
  have hbp (j) : ∀ x ∈ K, 0 ≤ D (b j) x := (hps (hbg j)).nonneg hJ v
  let C := 1 + |∫ x in K, D (w 0) x| + |∫ x in K, D (b 0) x|
  have he : Tendsto (fun j => (∫ x in K, g x*D (w j) x) - ∫ x in K, g x*D (b j) x)
      atTop (𝓝 0) := by
    refine same_tests (J := J) hK hwd hbd hwp hbp (C := C) (by unfold C; positivity)
      (fun j => ?_) (fun j => ?_) ?_ hg
    · rw [hwm]
      unfold C
      linarith [le_abs_self (∫ x in K, D (w 0) x), abs_nonneg (∫ x in K, D (b 0) x)]
    · rw [hbm]
      unfold C
      linarith [le_abs_self (∫ x in K, D (b 0) x), abs_nonneg (∫ x in K, D (w 0) x)]
    intro q hq
    let P (a : E → ℝ) (ε : ℝ) := ∫ x in K, q x*density J v (A a ε) x
    have hqc : ContinuousOn q K := fun x hx => (hq x hx).1.continuousAt.continuousWithinAt
    have hP {a} (ha : Good a) : ContinuousAt (P a) 0 := (hs a ha.1 ha.2).2 q hqc
    have hle {a c} (ha : Good a) (hc : Good c) (ε) (hε : ε ∈ Icc (0:ℝ) 1)
        (hle : ∀ x ∈ K, c x ≤ a x+ε) : P c 0 ≤ P a ε :=
      mass_mono hJ v hR ((hs a ha.1 ha.2).1 ε hε).1 (hps hc) hq
        (fun x hx => softMax_mono (by simpa only [add_zero] using hle x hx) le_rfl)
        (hcollar ha hc ε hε)
    have hlw : BddBelow (range fun j => P (w j) 0) := tests_bddBelow hK hwd hwp hwm hqc
    have hlb : BddBelow (range fun j => P (b j) 0) := tests_bddBelow hK hbd hbp hbm hqc
    have hantiw : Antitone (fun j => P (w j) 0) :=
      fun j k hjk => hle (hwg j) (hwg k) 0 h0 (fun x hx => by
        simpa only [add_zero] using hw.2.1 x hx hjk)
    have hantib : Antitone (fun j => P (b j) 0) :=
      fun j k hjk => hle (hbg j) (hbg k) 0 h0 (fun x hx => by
        simpa only [add_zero] using hb.2.1 x hx hjk)
    have hwc (j) : ContinuousOn (w j) K :=
      fun x hx => (hw.1 j x hx).1.continuousAt.continuousWithinAt
    have hbc (j) : ContinuousOn (b j) K :=
      fun x hx => (hb.1 j x hx).1.continuousAt.continuousWithinAt
    have heq : (⨅ j,P (w j) 0) = ⨅ j,P (b j) 0 :=
      le_antisymm
        (inf_test_le (B := fun j => P (b j)) hK hwc hbc hw.2.1 hb.2.1 hw.2.2 hb.2.2
          hlw (fun j => hP (hbg j)) (fun j k => hle (hbg j) (hwg k)))
        (inf_test_le (B := fun j => P (w j)) hK hbc hwc hb.2.1 hw.2.1 hb.2.2 hw.2.2
          hlb (fun j => hP (hwg j)) (fun j k => hle (hwg j) (hbg k)))
    have he := (tendsto_atTop_ciInf hantiw hlw).sub (tendsto_atTop_ciInf hantib hlb)
    rw [heq,sub_self] at he
    exact he
  have hlocal {a} (ha : Good a) :
      (∫ x in K, g x*D a x) = ∫ x in K, g x*density J v a x := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x _
    dsimp only
    by_cases h : g x = 0
    · simp [h]
    have hx' := hsup (subset_tsupport g h)
    have hag : A a 0 =ᶠ[𝓝 x] a := by
      filter_upwards [(((hs a ha.1 ha.2).1 0 h0).2.2).filter_mono
        (nhds_le_nhdsSet hx')] with y hy
      simpa only [A,add_zero] using hy
    exact congrArg (g x * ·) (density_local hag)
  exact he.congr' (Eventually.of_forall fun j => by
    dsimp only
    rw [hlocal (hwg j),hlocal (hbg j)])

end MAKH.BT
