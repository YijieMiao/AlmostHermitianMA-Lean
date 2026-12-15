module
public import Geometry.Horizontal
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.Orbit
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.AB.Section51

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 170000

/-- Replacing a vector by its corrected differential in both slots of
a bilinear form retains the quadratic remainder. -/
private theorem two_slots {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : V →L[ℝ] V →L[ℝ] ℝ) {w u : V} {K C t : ℝ} (hk : 0 ≤ K) (hH : ∀ A B, |H A B| ≤ K*‖A‖*‖B‖)
    (hC : 0 < C) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : ‖u‖ = 1) (he : ‖w-u‖ ≤ C*t^2) :
    |H w w - H u u| ≤ (2+C)*C*t^2*K := by
  have hw : ‖w‖ ≤ C+1 := (norm_le_norm_sub_add w u).trans
    (add_le_add (he.trans (mul_le_of_le_one_right hC.le (by nlinarith))) hu.le)
  have h₁ := hH (w-u) w
  have h₂ := hH u (w-u)
  rw [hu] at h₂
  rw [show H w w - H u u = H (w-u) w + H u (w-u) by
    rw [map_sub,_root_.sub_apply,map_sub]; ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  calc
    _ ≤ K*(C*t^2)*(C+1)+K*1*(C*t^2) := by gcongr
    _ = _ := by ring

private theorem weighted_rows {n : ℕ} (a v : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hv : ∀ i, |v i| ≤ b) :
    |∑ i, a i / 2 * v i| ≤ (∑ i, a i)/2 * b := by
  rw [Finset.sum_div,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (div_nonneg (ha i) (by norm_num))]
  exact mul_le_mul_of_nonneg_left (hv i) (div_nonneg (ha i) (by norm_num))


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "LC" => leviCivitaConnection I₀ M

/-- Section 5.1, Steps 4 and 5. The complete weighted remainder in the
radial frame. The sizes d and q and the two unit test vectors represent
the difference of the gradients and the gradient at the base point.
In a unitary frame take Y i = J x (X i). -/
theorem radial_sum
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (A B : TangentSpace I₀ p), ωg p A (J p B) = ⟪A,B⟫) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < r →
    ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x z t))
      (U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
      (F : ∀ T : TangentSpace I₀ x, ∀ t,
        TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x T t)),
      Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x z) P ∧ (∀ W, P 0 W = W) ∧
      (∀ T, Accel.Radial (x:=x) T (F T)) ∧
      (∀ T, ‖P 1 (U T)‖ = ‖T‖ ∧ J (maximalGeodesic I₀ M x z 1) (P 1 (U T)) =
        P 1 (U (J x T))) ∧
      let R := MAKH.Transport.R (J x) (nablaJ J x) z
      let y := maximalGeodesic I₀ M x z 1
      let γ := fun T => Accel.endpoint x T (F T) z (R T)
      let W : TangentSpace I₀ x → TangentSpace I₀ y := fun T => curveVelocity I₀ (γ T) 0
      let S : TangentSpace I₀ x → TangentSpace I₀ y := fun T => acceleration LC (γ T) 0
      ∀ (n : ℕ) (X Y : Fin n → TangentSpace I₀ x) (a : Fin n → ℝ),
        (∀ i, ‖X i‖ = 1) → (∀ i, ‖Y i‖ = 1) → (∀ i, 0 ≤ a i) →
      ∀ (D Z : TangentSpace I₀ x), ‖D‖ = 1 → ‖Z‖ = 1 →
      ∀ (H : TangentSpace I₀ y →L[ℝ] TangentSpace I₀ y →L[ℝ] ℝ) (d q K : ℝ),
        0 ≤ d → 0 ≤ q → q ≤ K → (∀ A B, |H A B| ≤ K*‖A‖*‖B‖) →
        let B := fun i => TwoPoint.raw J x (X i) (X i)
        let A := pairedRaw J x (LinearMap.id (R:=ℝ)) Z
        let f := fun (b : M) (V T : TangentSpace I₀ b) => ⟪TwoPoint.raw J b V V,T⟫
        let c := fun i T => ⟪S (X i) + S (Y i) + W (B i) -
          TwoPoint.raw J y (P 1 (U (X i))) (P 1 (U (X i))),P 1 T⟫
        let l := fun i =>
          ⟪-(LC).curvatureTensor x (X i) z (X i) - (LC).curvatureTensor x (Y i) z (Y i)
            + R (B i),Z⟫ - (pairSlope f x x (X i) Z z + A (R (X i)) (X i) + A (X i) (R (X i)))
        let e := fun T => H (W T) (W T) - H (P 1 (U T)) (P 1 (U T))
        |∑ i, a i / 2 * (d * c i D + q * (c i Z - l i) + (e (X i) + e (Y i)))| ≤
          C*(∑ i, a i)*(‖z‖*d+K*‖z‖^2) := by
  obtain ⟨C,r,hC,hr,h⟩ := horizontal_coefficient hJ hw hm
  let L := (2+C)*C
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C+L,min r 1,by positivity,by positivity,?_⟩
  intro x z hz
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
  obtain ⟨P,U,F,hP,h₀,hF,hu,hd,hc⟩ := h x z hz₁
  refine ⟨P,U,F,hP,h₀,hF,hu,?_⟩
  intro R y γ W S n X Y a hX hY ha D Z hD hZ H d q K hd' hq hqK hH B A f c l e
  have hk := hq.trans hqK
  have he (T : TangentSpace I₀ x) (ht : ‖T‖ = 1) : |e T| ≤ L*‖z‖^2*K :=
    two_slots H hk hH hC (norm_nonneg _) hz₂.le ((hu T).1.trans ht) (hd T ht)
  have hc₁ (i : Fin n) : |c i D| ≤ C*‖z‖ := (hc _ _ _ (hX i) (hY i) hD).1
  have hc₂ (i : Fin n) : |c i Z - l i| ≤ C*‖z‖^2 := (hc _ _ _ (hX i) (hY i) hZ).2
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  let b := d*(C*‖z‖)+K*(C*‖z‖^2)+(L*‖z‖^2*K+L*‖z‖^2*K)
  have hb (i : Fin n) :
      |d * c i D + q * (c i Z - l i) + (e (X i) + e (Y i))| ≤ b := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
      ((abs_add_le _ _).trans (add_le_add (he _ (hX i)) (he _ (hY i)))))
    rw [abs_mul,abs_mul,abs_of_nonneg hd',abs_of_nonneg hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hc₁ i) hd')
      (mul_le_mul hqK (hc₂ i) (abs_nonneg _) hk)
  refine (weighted_rows a _ ha hb).trans ?_
  unfold b
  linarith only [show 0 ≤ C*(∑ i, a i)*‖z‖*d by positivity,
    show 0 ≤ C*(∑ i, a i)*K*‖z‖^2 by positivity,show 0 ≤ L*(∑ i, a i)*‖z‖*d by positivity]

end MAKH.AB.Section51
