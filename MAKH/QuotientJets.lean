module

public import MAKH.TwoPointProjection
public import MAKH.QuotientReflection

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder
namespace MAKH.TwoPoint

variable {K A r l D b p q : ℝ}

private theorem weighted_cost (hr : 0 < r) (hD : 0 < D) (hl : 0 < l)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : 0 ≤ A) (hK : 8*A ≤ K)
    {s a d z N x H G : ℝ} (hs : 0 ≤ s) (hz : s ≤ z+K*r) (hN : N ≤ 2)
    (hx : (1+l*D)*x = p*D/r*a)
    (hh : G - (1+l*D)*H ≤ D/r^2 * (p*s^2+(q-p)*d^2+2*p*l*r*x*d+
      (l^2-b*l)*r^2*x^2)+4*p*A*D*N) :
    r^2/D*G - (1+l*D)*(r^2/D*H) ≤ cost K r p q (1-(1+l*D)⁻¹) b l a d z := by
  have he : l*r*x = p*(1-(1+l*D)⁻¹)*a := by
    have hc : 0 < 1+l*D := by positivity
    rw [show 1-(1+l*D)⁻¹ = l*D/(1+l*D) by field_simp; ring]
    calc
      _ = (l*r)*((1+l*D)*x)/(1+l*D) := by field_simp
      _ = _ := by rw [hx]; field_simp
  have hq : (l^2-b*l)*r^2*x^2 = (1-b/l)*p^2*(1-(1+l*D)⁻¹)^2*a^2 := by
    rw [show (l^2-b*l)*r^2*x^2 = (1-b/l)*(l*r*x)^2 by field_simp,he]
    ring
  rw [hq,show 2*p*l*r*x*d = 2*p^2*(1-(1+l*D)⁻¹)*a*d by
    rw [show 2*p*l*r*x*d = 2*p*(l*r*x)*d by ring,he];ring] at hh
  have hc : 4*p*A*N ≤ K := by
    linarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ p*A by positivity),
      mul_le_mul_of_nonneg_right hp' hA,hK]
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ r^2/D by positivity)
  rw [mul_add,← mul_assoc,div_mul_div_cancel₀ hD.ne',div_self (by positivity : r^2 ≠ 0),
    one_mul,show r^2/D*(4*p*A*D*N) = 4*p*A*N*r^2 by field_simp] at hh'
  unfold cost
  linarith only [hh',mul_le_mul_of_nonneg_right hc (sq_nonneg r),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hz 2) hp]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin n)

set_option maxHeartbeats 1000000 in
theorem sharp_variation (hj : IsComplexField j) {hw : IsPositiveForm j ωg}
    {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ}
    (hs : solution n hw hχ φ F b₀) (hf : HasDensity hw n φ f)
    {x y : M} {ex ey : Frame n E} (hx : ex.adapted j ωg x) (hy : ey.adapted j ωg y)
    {i : Fin n} (hr : 0 < r) (hD : 0 < D) (hl : 0 < l)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : 0 ≤ A) (hK : 8*A ≤ K)
    (hZ : ∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      (ey.Z j y Y i).re - (ex.Z j x X i).re ≤ K*(r+‖Y-X‖))
    (hv : ∀ X Y : V, let d := (Y i).re - (X i).re
      ey.D φ y Y - (1+l*D)*ex.D φ x X = p*D/r*d ∧
      (‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ ‖Y-X‖+K*r ∧ s ≤ 2 ∧
        ey.H φ y Y - (1+l*D)*ex.H φ x X ≤ D/r^2 * (p*s^2+(q-p)*d^2+
          2*p*l*r*ex.D φ x X*d+(l^2-b*l)*r^2*(ex.D φ x X)^2)+
          4*p*A*D*(‖X‖^2+‖Y‖^2))) :
    ∃ U W : Matrix (Fin n) (Fin n) ℂ, U.PosDef ∧ W.PosDef ∧
      U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      SharpContact i U W K r p q (1-(1+l*D)⁻¹) b l (1+l*D) (r^2/D) := by
  obtain ⟨U,hU,hux,hux'⟩ := Frame.projection hj hs hf hx
  obtain ⟨W,hW,hwy,hwy'⟩ := Frame.projection hj hs hf hy
  refine ⟨U,W,hU,hW,hux,hwy,hux',hwy',fun X => r^2/D*ex.H φ x X,fun Y => r^2/D*ey.H φ y Y,
    fun X => r^2/D*ex.D φ x (ex.Z j x X),fun Y => r^2/D*ey.D φ y (ey.Z j y Y),
    by simp [Frame.H_zero],by simp [Frame.DZ_zero],by simp [Frame.H_neg],?_,?_,?_,?_,?_⟩
  · intro X
    linarith only [congrArg (fun u => r^2/D*u) (hux' X)]
  · intro Y
    linarith only [congrArg (fun u => r^2/D*u) (hwy' Y)]
  · intro X Y hX hY
    rw [mul_left_comm (1+l*D),← mul_sub,(hv _ _).1]
    calc
      _ = p*r*((ey.Z j y Y i).re - (ex.Z j x X i).re) := by field_simp
      _ ≤ p*r*(K*(r+‖Y-X‖)) := mul_le_mul_of_nonneg_left (hZ X Y hX hY) (by positivity)
      _ ≤ _ := by
        have hk : 0 ≤ K := by linarith
        linarith only [mul_le_mul_of_nonneg_right hp' (show 0 ≤ K*r*(r+‖Y-X‖) by positivity)]
  · intro X Y hX hY
    obtain ⟨s,hs',hs'',_,hb⟩ := (hv X Y).2 hX hY
    have hx' := (hv X 0).1
    rw [Frame.D_zero,PiLp.zero_apply,Complex.zero_re] at hx'
    exact weighted_cost hr hD hl hp hp' hA hK hs' hs''
      (by nlinarith [norm_nonneg X,norm_nonneg Y]) (by linarith only [hx']) hb

  · have he := (radial_norm i).le
    obtain ⟨s,hs',_,hs'',hb⟩ := (hv (radial i) (-radial i)).2 he ((norm_neg _).le.trans he)
    have hx' := (hv (radial i) 0).1
    rw [Frame.D_zero,PiLp.zero_apply,Complex.zero_re,radial_coord,Complex.one_re] at hx'
    dsimp only at hb
    rw [PiLp.neg_apply,Complex.neg_re,radial_coord,Complex.one_re,
      show -(1:ℝ)-1 = -2 by norm_num] at hb
    exact weighted_cost hr hD hl hp hp' hA hK hs' (by simpa only [sub_add_cancel] using hs'')
      (by rw [norm_neg,radial_norm]; norm_num) (by linarith only [hx']) hb

end MAKH.TwoPoint
