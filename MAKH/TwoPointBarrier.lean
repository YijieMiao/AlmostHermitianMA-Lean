module

public import MAKH.TwoPointGap
public import MAKH.Modulus

@[expose] public section
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder MatrixOrder
namespace MAKH.TwoPoint

variable {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

def score (φ W : X → ℝ) (ψ : ℝ → ℝ) (L S : ℝ) (z : X × X) :=
  φ z.2 - φ z.1 - L*W z.1*ψ (min (dist z.1 z.2) S)

/-- The remaining local comparison task, in arbitrary unitary coordinates
beginning with the forward radial vectors. f is the MA volume ratio.
The contact is only required at strict positive maxima below scale S. -/
def Jets (i : ι) (φ W f : X → ℝ) (ψ p q : ℝ → ℝ) (K b a S : ℝ) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ x y, 0 < dist x y → dist x y < S →
    0 < score φ W ψ L S (x,y) → IsLocalMax (score φ W ψ L S) (x,y) →
    let r := dist x y
    let D := L*W x*ψ r
    ∃ (A B : Matrix ι ι ℂ) (l : ℝ),
      A.PosDef ∧ B.PosDef ∧ A.det.re = f x ∧ B.det.re = f y ∧
      threshold K ≤ l ∧ l ≤ a ∧
      Contact i A B K r (p r) (q r) (1-(1+l*D)⁻¹) b l (1+l*D) (r^2/D)

def err (Z ω : ℝ → ℝ) (n : ℕ) (a r : ℝ) :=
  Z r + (n+2:ℝ)*(a*ω r)

def SmallScale (Z ω p q : ℝ → ℝ) (n : ℕ) (K a : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] 0, 1/3 ≤ p r ∧ p r ≤ 1 ∧ p r+q r-p r^2 ≤ 0 ∧
    0 ≤ err Z ω n a r ∧ err Z ω n a r ≤ 1/2 ∧
      4*endpointCap K*err Z ω n a r + (2*K^2+7*K)*r < -4*q r

variable {φ W f : X → ℝ} {ψ p q Z ω : ℝ → ℝ} {K b a S d m C L : ℝ} {i : ι}

private theorem exclude (hK : 0 ≤ K) (hb : 9*(5*K)^2 ≤ b)
    (hj : Jets i φ W f ψ p q K b a S)
    {x y : X} (hr : 0 < dist x y) (hr' : dist x y ≤ 1) (hs : dist x y < S)
    (hL : 0 < L) (hpos : 0 < score φ W ψ L S (x,y))
    (hmax : IsLocalMax (score φ W ψ L S) (x,y))
    (hD : dist x y ≤ L*W x*ψ (dist x y))
    (hf : Real.log (f x) - Real.log (f y) ≤ Z (dist x y))
    (hφ : φ y - φ x ≤ ω (dist x y))
    (hsmall : let r := dist x y
              1/3 ≤ p r ∧ p r ≤ 1 ∧ p r+q r-p r^2 ≤ 0 ∧
              0 ≤ err Z ω (Fintype.card ι) a r ∧ err Z ω (Fintype.card ι) a r ≤ 1/2 ∧
                4*endpointCap K*err Z ω (Fintype.card ι) a r + (2*K^2+7*K)*r < -4*q r) :
    False := by
  obtain ⟨A,B,l,hA,hB,hx,hy,hl,ha,hc⟩ := hj L hL x y hr hs hpos hmax
  obtain ⟨hp,hp',hq,hE,hE',hbad⟩ := hsmall
  let r := dist x y
  let D := L*W x*ψ r
  have hD' : 0 < D := lt_of_lt_of_le hr hD
  have hl' : 0 < l := by unfold threshold at hl; nlinarith
  have hn : 0 < 1+l*D := by positivity
  have hd : D ≤ ω r := by
    simp only [score,min_eq_left hs.le] at hpos
    exact (sub_pos.mp hpos).le.trans hφ
  have hlog : Real.log (1+l*D) ≤ a*ω r :=
    (Real.log_le_sub_one_of_pos hn).trans (by
      rw [add_sub_cancel_left]
      exact mul_le_mul ha hd hD'.le (hl'.le.trans ha))
  have he : Real.log A.det.re - Real.log B.det.re +
      (Fintype.card ι+2:ℝ)*Real.log (1+l*D) ≤ err Z ω (Fintype.card ι) a r := by
    rw [hx,hy]
    exact add_le_add hf (mul_le_mul_of_nonneg_left hlog (by positivity))
  exact hbad.not_ge (gap hA hB hK hr hr' hp hp' hq hl hb (div_pos (pow_pos hr 2) hD')
    ((div_le_one hD').mpr ((show dist x y ^ 2 ≤ dist x y by nlinarith).trans hD))
    (by dsimp [D,r]; rw [add_sub_cancel_left,mul_assoc,mul_div_cancel₀ _ hD'.ne'])
    (sub_sub_cancel _ _) hc he hE hE')


/-- One uniform comparison. A positive maximum of a difference suffices.
No attainment of a quotient, or *a priori* gradient bound, is used. -/
theorem barrier [CompactSpace X] (i : ι) (hK : 0 ≤ K) (hb : 9*(5*K)^2 ≤ b)
    (hS : 0 < S) (hd : 0 < d) (hm : 0 < m)
    (hψ : ContinuousOn ψ (Icc 0 S)) (h0 : ψ 0 = 0)
    (hlo : ∀ r ∈ Icc 0 S, d*r ≤ ψ r)
    (hsmall : SmallScale Z ω p q (Fintype.card ι) K a) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ W f : X → ℝ), Continuous φ → Continuous W →
      (∀ x, m ≤ W x ∧ W x ≤ 1) → (∀ x y, φ y - φ x ≤ C) →
      (∀ x y, dist x y < S → Real.log (f x) - Real.log (f y) ≤ Z (dist x y)) →
      (∀ x y, dist x y < S → φ y - φ x ≤ ω (dist x y)) →
      Jets i φ W f ψ p q K b a S →
      ∀ x y, |φ x - φ y| ≤ L*ψ (min (dist x y) S) := by
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.and (Ioo_mem_nhdsGT (show 0 < min S 1 by positivity)))
  let ε := min δ S
  have he : 0 < ε := lt_min hδ hS
  obtain ⟨L,hL⟩ := exists_gt (max (1/(m*d)) (C/(m*d*ε)))
  have h₁ := (div_lt_iff₀ (mul_pos hm hd)).mp (lt_of_le_of_lt (le_max_left _ _) hL)
  have h₂ := (div_lt_iff₀ (mul_pos (mul_pos hm hd) he)).mp
    (lt_of_le_of_lt (le_max_right _ _) hL)
  have hL' : 0 < L := lt_of_lt_of_le (by positivity : 0 < 1/(m*d))
    ((le_max_left _ _).trans hL.le)
  refine ⟨L,hL',?_⟩
  intro φ W f hφ hW hw hφC hf hφm hj
  have hc : Continuous (score φ W ψ L S) := by
    have hd' : Continuous (fun z : X × X => min (dist z.1 z.2) S) :=
      (continuous_fst.dist continuous_snd).min continuous_const
    exact (hφ.comp continuous_snd |>.sub (hφ.comp continuous_fst)).sub
      ((continuous_const.mul (hW.comp continuous_fst)).mul
        (hψ.comp_continuous hd' fun _ => ⟨le_min dist_nonneg hS.le,min_le_right _ _⟩))
  have hu (x y : X) : φ y - φ x ≤ L*ψ (min (dist x y) S) := by
    have hm' : min (dist x y) S ∈ Icc 0 S := ⟨le_min dist_nonneg hS.le,min_le_right _ _⟩
    have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL'.le (hw x).2)
      ((mul_nonneg hd.le hm'.1).trans (hlo _ hm'))
    refine le_trans ?_ hh
    by_contra! h
    have hz : 0 < score φ W ψ L S (x,y) := sub_pos.mpr h
    obtain ⟨⟨u,v⟩,_,hmax⟩ := isCompact_univ.exists_isMaxOn ⟨(x,y),trivial⟩ hc.continuousOn
    have hp := hz.trans_le (hmax (mem_univ (x,y)))
    have hv := hp
    simp only [score,sub_pos] at hv
    have hr : 0 < dist u v := dist_pos.mpr (by
      intro heq
      rw [heq,dist_self,min_eq_left hS.le,h0,mul_zero,sub_self] at hv
      exact lt_irrefl _ hv)
    have hm'' : min (dist u v) S ∈ Icc 0 S := ⟨le_min hr.le hS.le,min_le_right _ _⟩
    have hl : L*(m*d)*min (dist u v) S ≤ L*W u*ψ (min (dist u v) S) := by
      rw [← mul_assoc,mul_assoc (L*m)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw u).1 hL'.le) (hlo _ hm'')
        (mul_nonneg hd.le hm''.1) (mul_nonneg hL'.le (hm.trans_le (hw u).1).le)
    have hr' : dist u v < ε := by
      by_contra! he'
      have hle := mul_le_mul_of_nonneg_left (le_min he' (min_le_right δ S))
        (show 0 ≤ L*(m*d) by positivity)
      linarith only [hle,hl,hv,hφC u v,h₂]
    have hs := hr'.trans_le (min_le_right _ _)
    rw [min_eq_left hs.le] at hl
    obtain ⟨hsm,hbnd⟩ := hgood ⟨hr,hr'.trans_le (min_le_left _ _)⟩
    exact exclude hK hb hj hr (hbnd.2.le.trans (min_le_right _ _)) hs hL' hp
      (hmax.isLocalMax univ_mem) ((le_mul_of_one_le_left hr.le h₁.le).trans hl)
      (hf u v hs) (hφm u v hs) hsm
  intro x y
  exact abs_sub_le_iff.mpr ⟨by simpa only [dist_comm y x] using hu y x,hu x y⟩

end MAKH.TwoPoint


