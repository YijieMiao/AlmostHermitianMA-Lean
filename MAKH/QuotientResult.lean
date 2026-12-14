module

public import MAKH.QuotientFrame
public import MAKH.QuotientRatio
public import MAKH.QuotientPeaks
public import MAKH.QuotientScale

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
open Manifold TauCeti.Manifold MAKH.GeoPath
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M]
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

/-- MA (2.9), (2.10), and the exact determinant ratio, with explicit
constants, for the original weighted quotient on a compact manifold.
Z is any nonnegative upper bound on the log-density increment. -/
theorem quotient_comparison (hdim : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ R ≤ 1 ∧
    ∀ {χ : TwoField E M} {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ},
    solution n hw hχ φ F b₀ → HasDensity hw n φ f →
    ∀ {S C Z : ℝ} {Ψ ψ : ℝ → ℝ} {x y : M},
    (∀ r, 0 < r → 0 < Ψ r) → (∀ r ∈ Ioo 0 S, Ψ r = ψ r) →
    let L := optimalSlope φ (weight K φ) Ψ
    let r := dist x y
    let D := φ y - φ x
    let l := rate K (φ x)
    let c := 1+l*D
    let p := P ψ r
    let q := Q ψ r
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    quotient φ (weight K φ) Ψ x y = L → 0 < r → r < R → r < S →
    ContDiffAt ℝ 2 ψ r → 1/3 ≤ p → p ≤ 1 → p+q-p^2 ≤ 0 →
    -C ≤ φ x → φ x ≤ 0 → Real.log (f x) - Real.log (f y) ≤ Z →
    r^2 ≤ D → (K^2+3*K)*r^2 ≤ -2*q → 0 ≤ Z →
    let Z' := Z+(n+2:ℝ)*(upper K C*D)
    Z' ≤ 1/2 →
    1+|q|/endpointCap K ≤ c^(n+2)*f x/f y ∧ c^(n+2)*f x/f y ≤ 1+2*Z' ∧
    D = L*weight K φ x*ψ r ∧ 0 < D ∧
    ∃ (ex ey : Frame n E) (U W : Matrix (Fin n) (Fin n) ℂ),
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧
      ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      U.PosDef ∧ W.PosDef ∧ U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      let t := l*D/c
      let N := star (contraction i t) * W * contraction i t
      let A := c • U
      N.PosDef ∧ N ≤ A ∧
      2*val W (radial i) - 2*c*val U (radial i) ≤ (4*q+(K^2+3*K)*r^2)*(D/r^2) ∧
      |q| *(D/r^2) ≤ val A (radial i)-val N (radial i) ∧
      (∀ Y : V, ‖Y‖ = 1 → val W Y ≤ endpointCap K*(D/r^2)) ∧
      A.det.re/N.det.re = c^(n+2)*f x/f y := by
  obtain ⟨K,R,hK,hR,hR',hfr⟩ := quotient_frames hdim hj hw hg i
  refine ⟨K,R,hK,hR,hR',?_⟩
  intro χ hχ φ F f b₀ hs hf S C Z Ψ ψ x y hΨ he L r D l c p q hL hg' hxy hr hrR hrS
    hψ hp hp' hq hC hC' hz hrD hsmall hZ Z' hE'
  obtain ⟨heD,hD,ex,ey,U,W,hx,hy,hgx,hgy,hU,hW,hu,hw',hu',hw'',hjet⟩ :=
    hfr hs hf hΨ he hL hg' hxy hr hrR hrS hψ ((by norm_num : (0:ℝ) ≤ 1/3).trans hp) hp'
  obtain ⟨hl,ha⟩ := rate_bounds hK hC hC'
  have hl' : 0 < l := (threshold_pos hK).trans_le hl
  have hc : 0 < c := by unfold c;exact add_pos zero_lt_one (mul_pos hl' hD)
  have ht : l*D/c = 1-c⁻¹ := by
    rw [eq_sub_iff_add_eq,← one_div,← add_div,add_comm]
    exact div_self hc.ne'
  have hlog : Real.log U.det.re - Real.log W.det.re +
      (Fintype.card (Fin n)+2:ℝ)*Real.log c ≤ Z' := by
    rw [hu,hw',Fintype.card_fin]
    refine add_le_add hz (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply (Real.log_le_sub_one_of_pos hc).trans
    rw [show c - 1 = l*D by unfold c;ring]
    exact mul_le_mul_of_nonneg_right ha hD.le
  have hE : 0 ≤ Z' := add_nonneg hZ
    (mul_nonneg (by positivity) (mul_nonneg (upper_pos hK C).le hD.le))
  have hrad : 0 < r^2 := by positivity
  have hstep := hjet.comparison hU hW hK hr (hrR.le.trans hR') hp hp' hq hl (strength_ge K)
    (div_pos hrad hD) ((div_le_one hD).mpr hrD)
    (by rw [add_sub_cancel_left,mul_assoc,mul_div_cancel₀ _ hD.ne'])
    (sub_sub_cancel _ _) hsmall hlog hE hE'
  obtain ⟨hn,ho,href,hgap,hend,hratio,hlo,hhi⟩ := hstep
  rw [hu,hw',Fintype.card_fin] at hratio
  rw [← hratio]
  refine ⟨hlo,hhi,heD,hD,ex,ey,U,W,hx,hy,hgx,hgy,hU,hW,hu,hw',hu',hw'',?_⟩
  dsimp only
  rw [ht]
  refine ⟨hn,ho,?_,?_,?_,rfl⟩
  · rw [← mul_div_assoc,le_div_iff₀ hrad]
    have hh : (r^2*(2*val W (radial i)-2*c*val U (radial i)))/D ≤ 4*q+(K^2+3*K)*r^2 := by
      rw [← div_mul_eq_mul_div]
      change 2*(r^2/D)*val W (radial i) - c*(2*(r^2/D)*val U (radial i)) ≤
        4*q+(K^2+3*K)*r^2 at href
      linarith only [href]
    rw [mul_comm _ (r^2)]
    exact (div_le_iff₀ hD).mp hh
  · rw [← mul_div_assoc,div_le_iff₀ hrad]
    have hh := (le_div_iff₀ hD).mp (by rw [← div_mul_eq_mul_div]; exact hgap :
      |q| ≤ r^2*(val (c • U) (radial i)-val (star (contraction i (1-c⁻¹)) * W *
      contraction i (1-c⁻¹)) (radial i))/D)
    rw [mul_comm _ (r^2)]
    exact hh
  · intro Y hY
    have hh := hend Y hY
    rw [div_mul_eq_mul_div,div_le_iff₀ hD] at hh
    rw [← mul_div_assoc,le_div_iff₀ hrad,mul_comm]
    exact hh

end MAKH.TwoPoint
