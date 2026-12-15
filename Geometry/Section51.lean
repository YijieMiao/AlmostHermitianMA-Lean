module

public import MAKH.OrbitTransportBlocks
public import MAKH.UnitaryMetric
public import Geometry.RadialLinear

/-!
# Section 5.1 of the eight-section manuscript

The graph comparison in DiniEndpoint uses a local unitary frame.
Here we prove the corrected differential estimate in the paper's radial
coordinates. The same parallel and unitary maps work for all horizontal
and vertical vectors. The estimate also covers their sums and differences.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH MAKH.GeoPath
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.AB.Section51

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

/-- For the direction D_X + I_Y, the velocity differs from U_z X + P_z Y
by at most C |z|² (|X| + |Y|). Here U is expressed in the parallel frame,
so the intrinsic unitary map U_z in the paper is P 1 ∘ U.
Setting Y = 0 gives the horizontal statement of Step 3. -/
theorem corrected_differential
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (x : M) (z : TangentSpace I₀ x), ‖z‖ < ε →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x z t))
        (U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x z) P ∧ (∀ W, P 0 W = W) ∧
        (∀ X, ‖P 1 (U X)‖ = ‖X‖ ∧ J (maximalGeodesic I₀ M x z 1) (P 1 (U X)) =
          P 1 (U (J x X))) ∧
        let R := MAKH.Transport.R (J x) (nablaJ J x) z
        ‖R‖ ≤ C * ‖z‖ ∧
        ‖U - (ContinuousLinearMap.id ℝ _ + R)‖ ≤ C * ‖z‖^2 ∧
        ∀ X : TangentSpace I₀ x, ∃ F, Accel.Radial (x:=x) X F ∧
        ∀ Y : TangentSpace I₀ x,
          let W : TangentSpace I₀ (maximalGeodesic I₀ M x z 1) :=
            curveVelocity I₀ (Accel.endpoint x X F z (R X + Y)) 0
          ‖W - P 1 (U X + Y)‖ ≤ C * ‖z‖^2 * (‖X‖ + ‖Y‖) := by
  obtain ⟨B,K,r,hB,hK,hr,hu⟩ := uniform_radial hJ hw hm
  obtain ⟨D,s,hD,hs,hb⟩ := Orbit.affine_blocks (E:=E) (M:=M)
  let L := K/2 + 3*B^2/4
  have hL : 0 < L := by unfold L; positivity
  let A := B/2 + L
  have hA : 0 < A := by unfold A; positivity
  let C := A + L + D*(1+A)
  refine ⟨C,min r (min s 1),by unfold C; positivity,by positivity,?_⟩
  intro x z hz
  obtain ⟨hz₁,hz'⟩ := lt_min_iff.mp hz
  obtain ⟨hz₂,hz₃⟩ := lt_min_iff.mp hz'
  obtain ⟨P,_,_,U,hP,h₀,_,_,_,h⟩ := hu x z hz₁
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨_,_,_,_,_,hi,_,hu₁,hu₂⟩ := h 1 h1
  rw [one_smul] at hu₂
  have hPn := hP.norm h1
  refine ⟨P,U 1,hP,h₀,fun X => ⟨(hPn _).trans (hi X).1,(hi X).2⟩,?_⟩
  let R := MAKH.Transport.R (J x) (nablaJ J x) z
  have hR : ‖R‖ ≤ A*‖z‖ := by
    let I := ContinuousLinearMap.id ℝ (TangentSpace I₀ x)
    calc
      ‖R‖ = ‖(I + R) - I‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖I + R - U 1‖ + ‖U 1 - I‖ := norm_sub_le_norm_sub_add_norm_sub (I+R) (U 1) I
      _ ≤ L*‖z‖^2 + B*‖z‖/2 := by rw [norm_sub_rev (I+R)]; exact add_le_add hu₂ hu₁
      _ ≤ A*‖z‖ := by
        unfold A
        nlinarith only [mul_le_mul_of_nonneg_left
          (show ‖z‖^2 ≤ ‖z‖ by nlinarith [norm_nonneg z]) hL.le]
  have hC : A ≤ C := by unfold C; nlinarith
  have hC' : L ≤ C := by unfold C; nlinarith
  refine ⟨hR.trans (by gcongr),hu₂.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)),?_⟩
  intro X
  obtain ⟨F,hF⟩ := Accel.radial_exists (E:=E) (M:=M) (x:=x) X
  refine ⟨F,hF,?_⟩
  intro Y W
  have hd := hb hF z (R X + Y) hz₂ hP h₀
  rw [riemannianExp_def x z] at hd
  have hrx : ‖R X‖ ≤ A * ‖X‖ :=
    (R.le_opNorm X).trans (mul_le_mul_of_nonneg_right
      (hR.trans (mul_le_of_le_one_right hA.le hz₃.le)) (norm_nonneg _))
  have hsum : ‖X‖ + ‖R X + Y‖ ≤ (1+A)*(‖X‖+‖Y‖) := by
    nlinarith only [norm_add_le (R X) Y,hrx,mul_nonneg hA.le (norm_nonneg Y)]
  have herr : ‖P 1 (X + (R X + Y)) - P 1 (U 1 X + Y)‖ ≤ L*‖z‖^2*‖X‖ := by
    rw [← map_sub,hPn,← add_assoc,add_sub_add_right_eq_sub,norm_sub_rev]
    exact ((U 1 - (ContinuousLinearMap.id ℝ _ + R)).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right hu₂ (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub W (P 1 (X + (R X + Y))) _).trans ?_
  refine (add_le_add (hd.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) herr).trans ?_
  calc
    _ ≤ D*‖z‖^2*((1+A)*(‖X‖+‖Y‖)) + L*‖z‖^2*(‖X‖+‖Y‖) := by gcongr; simp
    _ = (L+D*(1+A))*‖z‖^2*(‖X‖+‖Y‖) := by ring
    _ ≤ C*‖z‖^2*(‖X‖+‖Y‖) := by gcongr; unfold C; linarith

/-- In the same radial frame the acceleration has leading term −Rm(X,z)X.
Its remainder is quadratic on the corrected horizontal direction and of
first order on a perturbed direction with bounded vertical component. -/
theorem corrected_acceleration
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C K ε : ℝ, 0 < C ∧ 0 < K ∧ 0 < ε ∧
    ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ 1 →
      ∀ z : TangentSpace I₀ x, ‖z‖ < ε →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x z t))
        (U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x z) P ∧ (∀ W, P 0 W = W) ∧
        (∀ V, ‖P 1 (U V)‖ = ‖V‖ ∧ J (maximalGeodesic I₀ M x z 1) (P 1 (U V)) =
          P 1 (U (J x V))) ∧
        ∃ F, Accel.Radial (x:=x) X F ∧
        ∀ Y : TangentSpace I₀ x, ‖Y‖ ≤ 1 →
          let R := MAKH.Transport.R (J x) (nablaJ J x) z
          let γ := Accel.endpoint x X F z (R X + Y)
          let W : TangentSpace I₀ (maximalGeodesic I₀ M x z 1) := curveVelocity I₀ γ 0
          ‖W - P 1 (U X + Y)‖ ≤ C * ‖z‖^2 * (‖X‖ + ‖Y‖) ∧
          ∃ Z, P 1 Z = acceleration (leviCivitaConnection I₀ M) γ 0 ∧
            ‖Z‖ ≤ K*‖z‖ ∧ ‖Z + (leviCivitaConnection I₀ M).curvatureTensor x X z X‖ ≤ K*((1+C)*‖z‖ + ‖Y‖)*‖z‖ := by
  obtain ⟨C,r,hC,hr,h⟩ := corrected_differential hJ hw hm
  obtain ⟨s,K,hs,hK,ha⟩ := curvature_expansion (E:=E) (M:=M) (B:=C+1) (by positivity)
  refine ⟨C,K,min r (min s 1),hC,hK,by positivity,?_⟩
  intro x X hX
  have hlin := ha x X (by linarith)
  intro z hz
  obtain ⟨hz₁,hz'⟩ := lt_min_iff.mp hz
  obtain ⟨hz₂,hz₃⟩ := lt_min_iff.mp hz'
  obtain ⟨P,U,hP,h₀,hi,hR,_,hd⟩ := h x z hz₁
  obtain ⟨F,hF,hv⟩ := hd X
  refine ⟨P,U,hP,h₀,hi,F,hF,?_⟩
  intro Y hY R γ W
  refine ⟨hv Y,?_⟩
  have hrx : ‖R X‖ ≤ C*‖z‖ :=
    (R.le_opNorm X).trans ((mul_le_of_le_one_right (norm_nonneg _) hX).trans hR)
  have hsum := (norm_add_le (R X) Y).trans (add_le_add hrx (le_refl ‖Y‖))
  have hsize : ‖R X + Y‖ ≤ C+1 :=
    hsum.trans (add_le_add (mul_le_of_le_one_right hC.le hz₃.le) hY)
  obtain ⟨T,hT⟩ := (hP 1 (right_mem_Icc.mpr zero_le_one)).1
  let Z := T.symm (acceleration (leviCivitaConnection I₀ M) γ 0)
  have he : P 1 Z = acceleration (leviCivitaConnection I₀ M) γ 0 := by
    rw [hT]; exact T.apply_symm_apply _
  obtain ⟨h₁,h₂⟩ := hlin z (R X + Y) hz₂.le hsize F hF P hP h₀ Z he
  have h₃ : ‖z‖ + ‖R X + Y‖ ≤ (1+C)*‖z‖ + ‖Y‖ := by linarith only [hsum]
  exact ⟨Z,he,h₁,h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ hK.le) (norm_nonneg _))⟩

end MAKH.AB.Section51
