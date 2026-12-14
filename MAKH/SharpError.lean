module

public import MAKH.SharpSlope
public import MAKH.Frozen
public import TauCeti.Topology.MetricSpace.Holder

@[expose] public section
open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {κ : ℝ}

abbrev Space (d : Type*) [Fintype d] := EuclideanSpace ℝ d

def N (u : Space d → ℝ) : Space d → Matrix d d ℝ :=
  hessian (fun i => EuclideanSpace.single i 1) u

omit [DecidableEq d] in
theorem pair_sub_left (a b H : Matrix d d ℝ) :
    pair (a-b) H = pair a H - pair b H := by
  simp only [pair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq d] in
theorem pair_sub_right (a H K : Matrix d d ℝ) :
    pair a (H-K) = pair a H - pair a K := by
  simp only [pair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- An upper bound on the oscillation of the *frozen linear* operator. Only
a small oscillation of the slopes is used, with no Hölder assumption on them. -/
theorem flat_error {α H : ℝ≥0} {L ε : ℝ} (hl : 0 ≤ L) (he : 0 ≤ ε)
    {U : Set (Space d)} {u : Space d → ℝ} {a : Space d → Matrix d d ℝ}
    (plane : ∀ x ∈ U, ∀ y ∈ U,
      pair (a x) (N u x - N u y) ≤ L * dist x y ^ (α:ℝ))
    (b : Matrix d d ℝ) (hclose : ∀ x ∈ U, ∀ i j, |b i j - a x i j| ≤ ε)
    (hh : HolderOnWith H α (iteratedFDeriv ℝ 2 u) U) :
    HolderOnWith (L + (Fintype.card d : ℝ)^2 * ε * H).toNNReal α
      (fun x => pair b (N u x)) U := by
  have hu (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      pair b (N u x) - pair b (N u y) ≤
        (L + (Fintype.card d : ℝ)^2 * ε * H) * dist x y ^ (α:ℝ) := by
    have hd := hh.dist_le hx hy
    rw [dist_eq_norm] at hd
    have hn (i j : d) :
        |(N u x - N u y) i j| ≤ (H:ℝ) * dist x y ^ (α:ℝ) := by
      refine le_trans ?_ hd
      simpa [N, hessian, Fin.prod_univ_two, iteratedFDeriv_two_apply] using
        (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y).le_opNorm
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hp := pair_bound (a := b - a x) (hclose x hx) hn
    rw [pair_sub_left] at hp
    rw [← pair_sub_right, add_mul, mul_assoc _ (H:ℝ)]
    exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hp)).trans
      (add_le_add (plane x hx y hy) le_rfl)
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact abs_sub_le_iff.mpr ⟨hu x hx y hy, by rw [dist_comm]; exact hu y hy x hx⟩

/-- The supporting inequalities above are consequences of the original determinant
equation at the two points, even if the mixed arguments exit the spectral window. -/
theorem ma_plane {α : ℝ≥0} {H C : ℝ} {U : Set (Space d)}
    (hκ : 0 < κ) (h₁ : κ ≤ 1)
    (u : Space d → ℝ) (E : Space d → Matrix ι ι ℂ) (W : Space d → Matrix d ι ℂ)
    {f : Space d → ℝ} {K : ℝ≥0} (hf : HolderOnWith K α f U)
    (hN : ∀ x ∈ U, ‖N u x‖ ≤ H)
    (ht : ∀ x ∈ U, E x + project (W x) (N u x) ∈ window ι κ)
    (heq : ∀ x ∈ U, Real.log (E x + project (W x) (N u x)).det.re = f x)
    (hE : ∀ x ∈ U, ∀ y ∈ U, ‖E x - E y‖ ≤ C * dist x y ^ (α:ℝ))
    (hW : ∀ x ∈ U, ∀ y ∈ U, ‖project (W x) - project (W y)‖ ≤ C * dist x y ^ (α:ℝ))
    (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
    pair (slope (E x + project (W x) (N u x)) (project (W x))) (N u x - N u y) ≤
      (K + (Fintype.card ι : ℝ) * κ⁻¹ * (C + C * H)) * dist x y ^ (α:ℝ) := by
  have h := supporting hκ h₁ (E x) (W x) (ht x hx) (N u y)
  rw [op_exact hκ h₁ _ _ (ht x hx), heq x hx, pair_sub_right] at h
  have hv := op_variation hκ h₁ (E y) (E x) (W y) (W x) (N u y)
  rw [op_exact hκ h₁ _ _ (ht y hy), heq y hy] at hv
  have hv' : f y - op κ (E x) (W x) (N u y) ≤
      Fintype.card ι * κ⁻¹ * (C * dist x y ^ (α:ℝ) + C * dist x y ^ (α:ℝ) * H) := by
    refine ((le_abs_self _).trans hv).trans ?_
    rw [norm_sub_rev (E y), norm_sub_rev (project (W y))]
    have hH := (norm_nonneg _).trans (hN y hy)
    gcongr
    · exact hE x hx y hy
    · exact (norm_nonneg (E x - E y)).trans (hE x hx y hy)
    · exact hW x hx y hy
    · exact hN y hy
  have h₀ := hf.dist_le hx hy
  rw [Real.dist_eq] at h₀
  rw [pair_sub_right]
  linarith only [h, hv', (le_abs_self _).trans h₀]

end MAKH.Sharp
