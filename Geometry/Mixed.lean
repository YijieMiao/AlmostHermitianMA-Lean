module

public import Geometry.Section51
public import MAKH.AccelDifferential

/-!
# Mixed and vertical variations in Section 5.1

The second variations are derivatives of the actual radial endpoint curves.
For fixed horizontal X the same parallel transports are used at Y and -Y.
The geometry and radius are chosen before the potential or its jet bounds.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH MAKH.GeoPath
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.AB.Section51

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

/-- Pairing the gradient with the parallel field F(t)Y along the base geodesic
differentiates the affine subtraction in the mixed direction. -/
theorem affine_mixed {x : M} {X : TangentSpace I₀ x}
    {F : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hF : Accel.Radial (x:=x) X F) {v : M → ℝ} (hv : ContMDiff I₀ 𝓘(ℝ) 2 v)
    (Y : TangentSpace I₀ x) :
    deriv (fun t => mvfderiv I₀ v (maximalGeodesic I₀ M x X t) (F t Y)) 0 =
      hessian I₀ v x X Y := by
  let γ := maximalGeodesic I₀ M x X
  let W := fun t => F t Y
  let U := fun t => mgradient I₀ v (γ t)
  have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ 0 :=
    (geodesic_smooth X).mdifferentiableAt (by simp)
  have hu := mdifferentiable_mgradient hv
  have hU : MDifferentiableAt 𝓘(ℝ) (I₀).tangent
      (fun s ↦ TotalSpace.mk' E (γ s) (U s)) 0 := (hu _).comp 0 hγ
  obtain ⟨hW,hz⟩ := hF.2.self_of_nhds Y
  have hm := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ 0)
  have hd := (isMetricCompatible_leviCivitaConnection (I:=I₀) (M:=M)).hasDerivAt_inner_alongCurve
    hγ (differentiableAt_sectionCoord γ U hU hm)
      (differentiableAt_sectionCoord γ W (hW.mdifferentiableAt (by simp)) hm)
  have h₁ : alongCurve (leviCivitaConnection I₀ M) γ U 0 =
      leviCivitaConnection I₀ M (mgradient I₀ v) (γ 0) (curveVelocity I₀ γ 0) :=
    alongCurve_pullback _ γ (mgradient I₀ v) (hasMFDerivAt_curveVelocity hγ) (hu _)
  change alongCurve (leviCivitaConnection I₀ M) γ W 0 = 0 at hz
  rw [hz,h₁,inner_zero_right,add_zero,← hessian_def] at hd
  have hstart {y : M} (A B : TangentSpace I₀ y) (hy : y = x) (ha : A = X) (hb : B = Y) :
      hessian I₀ v y A B = hessian I₀ v x X Y := by subst y; rw [ha,hb]
  simpa only [U,W,inner_mgradient] using
    hd.deriv.trans (hstart _ _ (maximalGeodesic_zero _ _)
      (curveVelocity_maximalGeodesic_zero _ _) (hF.1 Y))

private theorem diagonal_error {y : M} (w : M → ℝ) {L c k r : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hr : r ≤ 1)
    (hH : ∀ A B : TangentSpace I₀ y, |hessian I₀ w y A B| ≤ L * ‖A‖ * ‖B‖)
    (hd : ‖mvfderiv I₀ w y‖ ≤ L)
    (W B Z : TangentSpace I₀ y) (hb : ‖B‖ ≤ 2)
    (hw : ‖W-B‖ ≤ c*r) (hz : ‖Z‖ ≤ k*r) :
    |hessian I₀ w y W W + mvfderiv I₀ w y Z - hessian I₀ w y B B| ≤
      ((4+c)*c+k)*L*r := by
  have hcr : 0 ≤ c*r := (norm_nonneg _).trans hw
  have hW : ‖W‖ ≤ c+2 :=
    (norm_le_norm_sub_add W B).trans (add_le_add
      (hw.trans (mul_le_of_le_one_right hc hr)) hb)
  have he : hessian I₀ w y W W + mvfderiv I₀ w y Z - hessian I₀ w y B B =
      hessian I₀ w y (W-B) W + hessian I₀ w y B (W-B) + mvfderiv I₀ w y Z := by
    simp only [hessian_def, map_sub, inner_sub_left, inner_sub_right]
    ring
  have h₁ : |hessian I₀ w y (W-B) W| ≤ L*(c*r)*(c+2) :=
    (hH _ _).trans (by gcongr)
  have h₂ : |hessian I₀ w y B (W-B)| ≤ L*2*(c*r) :=
    (hH _ _).trans (by gcongr)
  have h₃ : |mvfderiv I₀ w y Z| ≤ L*(k*r) := by
    rw [← Real.norm_eq_abs]
    exact ((mvfderiv I₀ w y).le_opNorm _).trans (mul_le_mul hd hz (norm_nonneg _) hL)
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

private theorem polarize {y : M} {w : M → ℝ} (hw : ContMDiff I₀ 𝓘(ℝ) 2 w)
    (A B : TangentSpace I₀ y) {p m d : ℝ}
    (hp : |p - hessian I₀ w y (A+B) (A+B)| ≤ d)
    (hm : |m - hessian I₀ w y (A-B) (A-B)| ≤ d) :
    |(p-m)/4 - hessian I₀ w y A B| ≤ d/2 := by
  have he : hessian I₀ w y (A+B) (A+B) - hessian I₀ w y (A-B) (A-B) =
      4 * hessian I₀ w y A B := by
    have hsymm := hessian_symm y hw.contMDiffAt B A
    simp only [hessian_def, map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right] at hsymm ⊢
    linarith only [hsymm]
  rw [abs_le] at hp hm ⊢
  constructor <;> linarith only [hp,hm,he]

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- Section 5.1, Step 2. The first conclusion controls every corrected
direction. The second polarizes at the two actual endpoints and subtracts
the mixed variation of the affine part. Its bound is independent of v.
For X = 0 the affine part has zero vertical second derivative. -/
theorem radial_variations
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (A B : TangentSpace I₀ p), ωg p A (J p B) = ⟪A,B⟫) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
    ∀ (x : M) (z X : TangentSpace I₀ x), ‖z‖ < r → ‖X‖ ≤ 1 →
    ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x z t))
      (F : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)),
      Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x z) P ∧
      (∀ W, P 0 W = W) ∧ Accel.Radial (x:=x) X F ∧
      let y := maximalGeodesic I₀ M x z 1
      let R := MAKH.Transport.R (J x) (nablaJ J x) z
      ∀ (w : M → ℝ) (K : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 w → 0 ≤ K →
        (∀ A B : TangentSpace I₀ y, |hessian I₀ w y A B| ≤ K*‖A‖*‖B‖) →
        ‖mvfderiv I₀ w y‖ ≤ K →
        let q := fun Y => deriv (deriv (w ∘ Accel.endpoint x X F z (R X + Y))) 0
        ∀ Y : TangentSpace I₀ x, ‖Y‖ ≤ 1 →
        |q Y - hessian I₀ w y (P 1 (X+Y)) (P 1 (X+Y))| ≤ C*K*‖z‖ ∧
        (∀ v : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 v →
          |((q Y - q (-Y))/4 -
            deriv (fun t => mvfderiv I₀ v (maximalGeodesic I₀ M x X t) (F t Y)) 0) -
            (hessian I₀ w y (P 1 X) (P 1 Y) - hessian I₀ v x X Y)| ≤ C*K*‖z‖/2) ∧
        (X = 0 → |q Y - hessian I₀ w y (P 1 Y) (P 1 Y)| ≤ C*K*‖z‖) := by
  obtain ⟨_,k,r₀,_,hk,hr₀,ha⟩ := corrected_acceleration hJ hw hm
  obtain ⟨B,r₁,hB,hr₁,hb⟩ := corrected_differential hJ hw hm
  obtain ⟨D,r₂,hD,hr₂,hblocks⟩ := Orbit.affine_blocks (E:=E) (M:=M)
  let c := D*(2+B)+B
  have hc : 0 < c := by unfold c; positivity
  let C := (4+c)*c+k
  refine ⟨C,min r₀ (min r₁ (min r₂ 1)),by unfold C; positivity,by positivity,?_⟩
  intro x z X hz hX
  obtain ⟨hz₀,hz'⟩ := lt_min_iff.mp hz
  obtain ⟨hz₁,hz''⟩ := lt_min_iff.mp hz'
  obtain ⟨hz₂,hz₃⟩ := lt_min_iff.mp hz''
  have h := ha x X hX
  obtain ⟨P,_,hP,h₀,_,F,hF,ha'⟩ := h z hz₀
  obtain ⟨_,_,_,_,_,hR,_,_⟩ := hb x z hz₁
  refine ⟨P,F,hP,h₀,hF,?_⟩
  intro y R w K hreg hK hH hd q
  have hPn := hP.norm (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  have hrx : ‖R X‖ ≤ B * ‖z‖ :=
    (R.le_opNorm X).trans ((mul_le_of_le_one_right (norm_nonneg _) hX).trans hR)
  have hh (Y : TangentSpace I₀ x) (hY : ‖Y‖ ≤ 1) :
      |q Y - hessian I₀ w y (P 1 (X+Y)) (P 1 (X+Y))| ≤ C*K*‖z‖ := by
    let γ := Accel.endpoint x X F z (R X + Y)
    let W : TangentSpace I₀ y := curveVelocity I₀ γ 0
    obtain ⟨_,Z,hZ,hzZ,_⟩ := ha' Y hY
    have hsum : ‖X‖ + ‖R X + Y‖ ≤ 2+B := by
      linarith only [hX,hY,norm_add_le (R X) Y,
        hrx.trans (mul_le_of_le_one_right hB.le hz₃.le)]
    have hv : ‖W - P 1 (X+Y)‖ ≤ c*‖z‖ := by
      have ht := hblocks hF z (R X + Y) hz₂ hP h₀
      rw [riemannianExp_def x z] at ht
      have hc' : ‖P 1 (X+(R X + Y)) - P 1 (X+Y)‖ ≤ B*‖z‖ := by
        rw [← map_sub,hPn,show X+(R X + Y)-(X+Y) = R X by abel]
        exact hrx
      refine (norm_sub_le_norm_sub_add_norm_sub W (P 1 (X+(R X + Y))) _).trans ?_
      have hsq : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      refine (add_le_add (ht.trans (show _ ≤ D*‖z‖*(2+B) by gcongr)) hc').trans_eq ?_
      unfold c
      ring
    have hu : ‖P 1 (X+Y)‖ ≤ 2 := by
      rw [hPn]
      exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨hs,he⟩ := Accel.endpoint_smooth x hF z (R X + Y)
    have haux {a : M} (V A : TangentSpace I₀ a) (he' : a = y)
        (hV : V = W) (hA : P 1 Z = A) :
        hessian I₀ w a V V + mvfderiv I₀ w a A =
          hessian I₀ w y W W + mvfderiv I₀ w y (P 1 Z) := by
      rw [he',hV,← hA]
    have hq : q Y = hessian I₀ w y W W + mvfderiv I₀ w y (P 1 Z) :=
      (Accel.scalar_acceleration hreg hs).trans (haux _ _ he rfl hZ)
    rw [hq]
    exact diagonal_error w hK hc.le hz₃.le hH hd W _ (P 1 Z) hu hv
      (show ‖P 1 Z‖ ≤ k*‖z‖ by rw [hPn]; exact hzZ)
  intro Y hY
  have hp := hh Y hY
  have hn := hh (-Y) (by rw [norm_neg]; exact hY)
  refine ⟨hp,?_,?_⟩
  · intro v hv
    rw [affine_mixed hF hv,sub_sub_sub_cancel_right]
    rw [map_add] at hp
    rw [← sub_eq_add_neg,map_sub] at hn
    exact polarize hreg (P 1 X) (P 1 Y) hp hn
  · intro hzero
    rw [show X + Y = Y by rw [hzero,zero_add]] at hp
    exact hp

end MAKH.AB.Section51
