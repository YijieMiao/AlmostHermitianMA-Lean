module

public import DiniEndpoint.ABRescaleChart
public import DiniEndpoint.ABProfileBounds

@[expose] public section
noncomputable section
open Matrix Set Module Bundle Metric
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.ABSharp
open MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {i₀ : Fin n}

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε L : ℝ} {Ω : ℝ → ℝ} {u : M → ℝ} {b : ℝ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

structure UnitFields (d : chartDiagonal J ωg u o i₀) (Ω : ℝ → ℝ) (R ε L : ℝ) where
  H : ℕ → E → Mat
  D : ℕ → E → Mat
  K : ℕ → E → Mat
  balls : ∀ j y, ‖y‖ ≤ 1 →
    let W := rescaling i₀ (mass Ω R ε j)
    let U := normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε))
    let z := chartAt E o o + radius R j • y
    W * chartMatrix J ωg o d.v (U j) z * W = 1 + H j y ∧
    W * chartMatrix J ωg o d.v (U (j+1)) z * W = 1 + H j y + D j y + K j y
  frozen : ∀ j x, ‖x‖ ≤ 1/2 →
    let W := rescaling i₀ (mass Ω R ε j)
    D j x = W * (stretched i₀ (mass Ω R ε (j+1)) (fun _ => 1) -
      stretched i₀ (mass Ω R ε j) (fun _ => 1)) * W
  outside : ∀ j y, 3/4 < ‖y‖ → ‖y‖ ≤ 1 → D j y = 0 ∧ K j y = 0
  size : ∀ j, UnitEst (H j) (L*weight Ω R ε j) ∧
    UnitEst (D j) (L*(ε*Ω (radius R j))) ∧
    UnitEst (K j) ((L*weight Ω R ε j)*(L*(ε*Ω (radius R j))))


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem profile_matrix_bounds (i₀ : Fin n) (Ω : ℝ → ℝ) (R ε C : ℝ) (hC : 1 ≤ C)
    (hn : 2 ≤ n) (hR : 0 < R) (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1)
    (k : ℕ) (V F G P Q P₀ Q₀ : E → Mat)
    (hV : UnitEst V (C*radius R k)) (hF : UnitEst F (C*radius R k))
    (hG : UnitEst G (C*radius R k)) (hP : UnitEst P (C*radius R k))
    (hQ : UnitEst Q (C*radius R k)) (hP₀ : UnitEst P₀ C) (hQ₀ : UnitEst Q₀ C) :
    let s := mass Ω R ε k
    let L := stretch n Ω R ε
    let T := shrink n Ω R ε
    let W := rescaling i₀ s
    let B := 10*C
    UnitEst (fun x => W * (V x + ((L k - L 0) • F x + (T k - T 0) • G x)) * W)
      (B*weight Ω R ε k) ∧
    UnitEst (fun x => W * ((L (k+1)-L k) • P₀ x + (T (k+1)-T k) • Q₀ x) * W)
      (B*(ε * Ω (radius R k))) ∧
    UnitEst (fun x => W * ((L (k+1)-L k) • P x + (T (k+1)-T k) • Q x) * W)
      ((B*weight Ω R ε k)*(B*(ε * Ω (radius R k)))) := by
  intro s L T W B
  let t := mass Ω R ε (k+1)
  let δ := ε * Ω (radius R k)
  let a := s ^ (1/(n:ℝ))
  let b := s ^ (1-1/(n:ℝ))
  let e := s ^ (-1/(n:ℝ))
  have hs : 1 ≤ s := (mass_interval hd k).1
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hδ : 0 ≤ δ := (hd k).1
  have ht : t-s = δ := by unfold t s mass δ; rw [Finset.sum_range_succ]; ring
  have hst : s ≤ t := sub_nonneg.mp (ht.symm ▸ hδ : 0 ≤ t-s)
  have ha : a * e = 1 := by
    unfold a e
    rw [← Real.rpow_add hs0,neg_div,add_neg_cancel,Real.rpow_zero]
  have hb : a * b = s := by
    unfold a b
    rw [← Real.rpow_add hs0,add_sub_cancel,Real.rpow_one]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hb' : 1 ≤ b := Real.one_le_rpow hs
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn'))
  have he : e ≤ 1 := (Real.rpow_le_rpow_of_nonpos zero_lt_one hs
    (show -1/(n:ℝ) ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))).trans
      (Real.one_rpow _).le
  have he0 : 0 ≤ e := (Real.rpow_pos_of_pos hs0 _).le
  have hL : |L k - L 0| ≤ b := by
    have h0 : L 0 = 1 := by simp [L,stretch,mass]
    rw [h0]; change |b - 1| ≤ b; exact abs_le.mpr (by constructor <;> linarith)
  have hT : |T k - T 0| ≤ b := by
    have h0 : T 0 = 1 := by simp [T,shrink,mass]
    rw [h0]; change |e - 1| ≤ b; exact abs_le.mpr (by constructor <;> linarith)
  have hL' : |L (k+1) - L k| ≤ δ*e := by
    have H := dilation_increment i₀ hs hst i₀
    simp only [dilation,ite_true,ht] at H
    exact H
  have hT' : |T (k+1) - T k| ≤ δ*e := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨i,hi⟩ := exists_ne i₀
    have H := dilation_increment i₀ hs hst i
    simp only [dilation,ite_eq_right hi,ht] at H
    exact H
  have hW : ‖W‖^2 ≤ a := rescaling_norm i₀ hs
  have ha0 : 0 ≤ a := (sq_nonneg _).trans hW
  have hC0 := zero_le_one.trans hC
  have hr := radius_pos hR k
  have hx {X : E → Mat} {A D : ℝ} (h : UnitEst X A) (h' : a*A ≤ D) :
      UnitEst (fun x => W * X x * W) D := by
    apply ((h.mulLeft W).mulRight W).mono
    rw [mul_right_comm,← sq]
    exact (mul_le_mul_of_nonneg_right hW h.nonneg).trans h'
  have hy {X Y : E → Mat} {A : ℝ} (h : UnitEst X A) (h' : UnitEst Y A) :
      UnitEst (fun x => W * ((L (k+1)-L k) • X x + (T (k+1)-T k) • Y x) * W)
        (2*A*δ) := by
    apply hx ((h.smul _).add (h'.smul _))
    calc
      _ ≤ a * (δ*e*A + δ*e*A) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hL' h.nonneg)
          (mul_le_mul_of_nonneg_right hT' h.nonneg)) ha0
      _ = 2*A*δ := by linear_combination 2*A*δ*ha
  refine ⟨?_,(hy hP₀ hQ₀).mono ?_,(hy hP hQ).mono ?_⟩
  · apply hx (hV.add ((hF.smul _).add (hG.smul _)))
    have hA := hV.nonneg
    calc
      _ ≤ a * (b*(C*radius R k) + (b*(C*radius R k) + b*(C*radius R k))) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hA hb')
          (add_le_add (mul_le_mul_of_nonneg_right hL hA)
           (mul_le_mul_of_nonneg_right hT hA))) ha0
      _ = 3*C*weight Ω R ε k := by
        change _ = 3*C*(radius R k * s)
        linear_combination 3*C*radius R k*hb
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold B; linarith) (weight_bounds hR hd k).1
  · exact mul_le_mul_of_nonneg_right (by unfold B; linarith) hδ
  · change _ ≤ (B*(radius R k * s))*(B*δ)
    have hB : 1 ≤ B := by unfold B; linarith
    have h1 : 2*(C*radius R k) ≤ B*(radius R k * s) := by
      rw [← mul_assoc,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (show 2*C ≤ B by unfold B; linarith) hr.le).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hB) hr.le) hs)
    exact mul_le_mul h1 (le_mul_of_one_le_left hδ hB) hδ (by unfold B; positivity)

end MAKH.ABSharp
