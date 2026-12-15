module

public import DiniEndpoint.ABRescaleCenter
public import DiniEndpoint.ABRescaleSeries
public import DiniEndpoint.ABLocalDet

/-! Matrix errors for the chart construction. The normalized moving
frame is evaluated on the actual smooth potentials on the manifold. -/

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

theorem DiagonalPlane.normalized {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}
    (d : DiagonalPlane j A i₀) : entries j A d.v = 1 := by
  ext i k
  apply Complex.ext <;> simp [entries,d.orth,d.skew,Matrix.one_apply,apply_ite]

theorem diagonal_one : diagonalForm (fun _ : Fin n => 1) = 1 := by
  simp [diagonalForm, Matrix.diagonal_one]

theorem entries_hermitian {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hj : ∀ X, j (j X) = -X)
    (hs : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (v : Fin n → E) : (entries j A v).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i k
  apply Complex.ext
  · have h := ht (v i) (j (v k))
    rw [hj,map_neg] at h
    change A (v k) (j (v i)) = A (v i) (j (v k))
    linarith only [h, hs (v k) (j (v i))]
  · change -A (v k) (v i) = A (v i) (v k)
    exact (hs (v i) (v k)).symm

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε L : ℝ} {Ω : ℝ → ℝ} {u : M → ℝ} {b : ℝ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

structure ChartErrors (d : chartDiagonal J ωg u o i₀) (Ω : ℝ → ℝ) (R ε L : ℝ) where
  H : ℕ → M → Mat
  D : ℕ → M → Mat
  K : ℕ → M → Mat
  balls : ∀ j z, z ∈ closedBall (chartAt E o o) (radius R j) →
    let W := rescaling i₀ (mass Ω R ε j)
    let U := normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε))
    let p := (chartAt E o).symm z
    W * chartMatrix J ωg o d.v (U j) z * W = 1 + H j p ∧
    W * chartMatrix J ωg o d.v (U (j+1)) z * W = 1 + H j p + D j p + K j p
  frozen : ∀ j x, chartRadius E o R x ≤ radius R j / 2 →
    let W := rescaling i₀ (mass Ω R ε j)
    D j x = W * (stretched i₀ (mass Ω R ε (j+1)) (fun _ => 1) -
      stretched i₀ (mass Ω R ε j) (fun _ => 1)) * W
  outside : ∀ j x, radius R j ≤ chartRadius E o R x → D j x = 0 ∧ K j x = 0
  size : ∀ j x, ‖H j x‖ ≤ L * weight Ω R ε j ∧
    ‖D j x‖ ≤ L * (ε * Ω (radius R j)) ∧
    ‖K j x‖ ≤ (L * weight Ω R ε j) * (L * (ε * Ω (radius R j)))
  varying : ∀ j x y, chartRadius E o R x < radius R j → chartRadius E o R y < radius R j →
    ‖H j x-H j y‖ ≤ L * weight Ω R ε j * (dist x y / radius R j)
  cutoff : ∀ j x y,
    ‖D j x-D j y‖ ≤ L * (ε * Ω (radius R j)) * (dist x y / radius R j) ∧
    ‖K j x-K j y‖ ≤ (L * weight Ω R ε j) * (L * (ε * Ω (radius R j))) *
      (dist x y / radius R j)

namespace ChartErrors
variable {d : chartDiagonal J ωg u o i₀} (p : ChartErrors d Ω R ε L)

include p in
theorem positive (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hR : 0 < R) (hf : Fits E o R) (hm : ∀ i, 0 < mass Ω R ε i)
    (hb : ∀ i, L * weight Ω R ε i ≤ 1/16)
    (he : ∀ i, L * (ε * Ω (radius R i)) ≤ 1/16) :
    BallPositive J ωg u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε)) := by
  intro i z hz
  let q := (chartAt E o).symm z
  let W := rescaling i₀ (mass Ω R ε i)
  let U := normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε)) (i+1)
  let B := chartForm J ωg o U z
  let A := chartMatrix J ωg o d.v U z
  have hz' := hf (closedBall_subset_closedBall (radius_mem hR i).2 hz)
  have hz'' : z ∈ (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using hz'
  have hj := frame_square hJ o hz''
  have hs : ∀ X Y, B X Y = -B Y X := localForm_skew (form_skew hw o z)
  have ht : ∀ X Y, B (inFrame J o z X) (inFrame J o z Y) = B X Y :=
    localForm_type hj (form_type hw o hz'')
  have hh : A.IsHermitian := entries_hermitian hj hs ht d.v
  have hw' : W.IsHermitian := (rescaling_pos i₀ (hm i)).isHermitian
  have hnew : W * A * W = 1 + p.H i q + p.D i q + p.K i q := (p.balls i z hz).2
  have herr : (p.H i q+p.D i q+p.K i q).IsHermitian := by
    have h : (W * A * W).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_mul,conjTranspose_mul,hw'.eq,hh.eq,mul_assoc]
    rw [hnew,add_assoc 1,add_assoc 1] at h
    simpa only [add_sub_cancel_left] using h.sub (Matrix.isHermitian_one)
  obtain ⟨hx,hy,hk⟩ := p.size i q
  have hxy : ‖p.D i q‖ + ‖p.K i q‖ ≤ 1/8 := by
    have h := mul_le_mul (hb i) (he i) ((norm_nonneg _).trans hy) (by norm_num)
    linarith only [hk,h,hy,he i]
  exact entries_positive hd hj hs ht (positive_at_step i₀ (hm i) zero_lt_one
    (le_of_eq (one_smul ℝ (1:Mat))) herr (by linarith only [hx,hb i]) hxy hnew)

def toScaled (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hR : 0 < R) (hf : Fits E o R)
    (hv : ∀ z ∈ closedBall (chartAt E o o) R, (entries (inFrame J o z) (inFrameForm χ o z) d.v).det ≠ 0)
    {A : ℕ → M → ℝ} (ha : A 0 = 0)
    (hs : ∀ i, solution n hw hχ (normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε)) i) (A i) b) :
    ScaledFields i₀ (fun _ => 1) (chartRadius E o R) A Ω R ε L where
  H := p.H
  E := p.D
  K := p.K
  initial := by simp [ha]
  inside := by
    intro j x hx W
    have hxs : x ∈ (chartAt E o).source := by
      by_contra h
      rw [chartRadius,ite_eq_right h] at hx
      exact not_lt_of_ge (radius_mem hR j).2 hx
    rw [chartRadius,ite_eq_left hxs] at hx
    have hxb := mem_closedBall.mpr hx.le
    have hxb' := closedBall_subset_closedBall (radius_mem hR j).2 hxb
    have hc := p.balls j _ hxb
    dsimp only at hc
    rw [(chartAt E o).left_inv hxs] at hc
    have hdif := chart_increment hd hJ hs (hf hxb') d.v (hv _ hxb') j
    rw [(chartAt E o).left_inv hxs] at hdif
    rw [diagonal_one]
    exact ⟨_,_,hc.1,hc.2,hdif⟩
  frozen := p.frozen
  outside := fun j x hx => ⟨datum_germ hd hJ (hs (j+1)) (hs j)
    (off_increment hR hf u _ j x hx),p.outside j x hx⟩
  size := p.size
  varying := p.varying
  cutoff := p.cutoff

end ChartErrors
end MAKH.ABSharp
