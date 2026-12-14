module

public import MAKH.QuotientJets
public import MAKH.QuotientContact
public import MAKH.GeoPathGlobal

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder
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

/-- At the original quotient maximizer, construct the two true equation
matrices in radial-adapted frames and retain the sharp reflected jet. -/
theorem quotient_frames (hdim : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ R ≤ 1 ∧
    ∀ {χ : TwoField E M} {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ},
    solution n hw hχ φ F b₀ → HasDensity hw n φ f →
    ∀ {S : ℝ} {Ψ ψ : ℝ → ℝ} {x y : M},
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
    ContDiffAt ℝ 2 ψ r → 0 ≤ p → p ≤ 1 →
    D = L*weight K φ x*ψ r ∧ 0 < D ∧
    ∃ (ex ey : Frame n E) (U W : Matrix (Fin n) (Fin n) ℂ),
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧
      ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      U.PosDef ∧ W.PosDef ∧ U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      SharpContact i U W K r p q (1-c⁻¹) (strength K) l c (r^2/D) := by
  obtain ⟨H₀,hH₀,hf⟩ := aligned_frames hdim hj hw hg i
  have hframe := paired_of_aligned hH₀ hf
  let H := 3*H₀+2*H₀^2
  obtain ⟨A,R₁,hA,hR₁,_,hu⟩ := uniform_contact (M:=M) (E:=E)
  let K := max (8*A) H
  have hK : 0 ≤ K := le_trans (by positivity : 0 ≤ 8*A) (le_max_left _ _)
  have hH : H ≤ K := le_max_right _ _
  refine ⟨K,min 1 R₁,hK,lt_min zero_lt_one hR₁,min_le_left _ _,?_⟩
  intro χ hχ φ F f b₀ hs hf S Ψ ψ x y hΨ he L r D l c p q hL hgreat hxy hd hρ hd' hψ' hp hp'
  obtain ⟨heD,_,hmax⟩ := quotient_contact (fun _ => Real.exp_pos _) hΨ he ⟨hd,hd'⟩ hgreat hxy
  have hψp : 0 < ψ r := (hΨ r hd).trans_eq (he r ⟨hd,hd'⟩)
  have hD : 0 < D := (mul_pos (mul_pos hL (Real.exp_pos _)) hψp).trans_eq heD.symm
  have hl₀ : 0 < l := mul_pos (threshold_pos hK) (Real.exp_pos _)
  obtain ⟨U,e,he,ht,hvar⟩ := hu x y hd (hρ.trans_le (min_le_right _ _))
  obtain ⟨ex,ey,hx,hy,hgx,hgy,hx',hy',hc,hz⟩ :=
    hframe x y hd (hρ.trans_le (min_le_left _ _)) U e he ht
  have hZ (X Y : V) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
      (ey.Z j y Y i).re - (ex.Z j x X i).re ≤ K*(dist x y+‖Y-X‖) :=
    (hz X Y hX hY).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have step := sharp_variation (b:=strength K) (q:=Q ψ (dist x y)) hj hs hf hx hy
    hd hD hl₀ hp hp' hA.le (le_max_left _ _) hZ
  suffices hh : ∃ U W : Matrix (Fin n) (Fin n) ℂ,
      U.PosDef ∧ W.PosDef ∧ U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      SharpContact i U W K r p q (1-c⁻¹) (strength K) l c (r^2/D) by
    obtain ⟨A,B,hAB⟩ := hh
    exact ⟨heD,hD,ex,ey,A,B,hx,hy,hgx,hgy,hAB⟩
  apply step
  intro X Y
  have hv := hvar φ (Φ K) ψ (b:=strength K) (l:=rate K (φ x)) (D:=D) (q:=Q ψ (dist x y))
    hs.1 hd' hL.le ((Φ_smooth K).contDiffAt.of_le (by simp)) hψ'
    (by rw [Φ_deriv]) (Φ_second K _) rfl rfl hp hψp heD hmax
    (atPoint x ex X) (U.symm (atPoint y ey Y))
  dsimp only at hv ⊢
  rw [U.apply_symm_apply,(hx' X).2,(hy' Y).2,U.symm.norm_map,(hx' X).1,(hy' Y).1] at hv
  refine ⟨hv.1,?_⟩
  intro hX hY
  refine ⟨_,norm_nonneg _,(hc X Y hX hY).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hH hd.le)),?_,?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [U.symm.norm_map,(hx' X).1,(hy' Y).1]
    linarith only [hX,hY]
  rw [Frame.H,Frame.H,hgx,hgy]
  exact hv.2

end MAKH.TwoPoint
