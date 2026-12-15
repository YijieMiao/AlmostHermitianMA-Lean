module

public import Geometry.KahlerIdentification

/-! # Normalizing the Kähler volume in Section 7.4

Integrals are taken with respect to the oriented top form. The normalized
volume is the top form multiplied by the reciprocal of its integral. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic MAKH.PaperOne
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {F u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 150000

def totalVolume (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) : ℝ :=
  integralTopForm (orientation hd hJ hw) ((back hw).wedgePow n).1

def normalizedIntegral (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (f : M → ℝ) : ℝ :=
  integralTopForm (orientation hd hJ hw)
    (fun x => f x • ((totalVolume hd hJ hw)⁻¹ • ((back hw).wedgePow n).1 x))

theorem normalized_exp (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (F : M → ℝ) :
    normalizedIntegral hd hJ hw (fun x => Real.exp (F x)) =
      mass hd hJ hw F / totalVolume hd hJ hw := by
  rw [div_eq_inv_mul,mass,← integralTopForm_smul,normalizedIntegral]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_comm]

variable [CompactSpace M] [ConnectedSpace M]

theorem totalVolume_pos (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) :
    0 < totalVolume hd hJ hw := by
  let f : M → ℝ := fun _ => 0
  have hf : Continuous f := continuous_const
  have he : mass hd hJ hw f = totalVolume hd hJ hw := by
    simp only [mass,totalVolume,f,Real.exp_zero,one_smul]
  have hlt := mass_strict_mono hd hn hJ hw hf (hf.add (continuous_const (y:=(1:ℝ))))
    (fun x => by simp)
  change mass hd hJ hw f < mass hd hJ hw (fun x => f x + 1) at hlt
  rw [mass_shift,he] at hlt
  by_contra! h
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  exact hlt.not_ge ((mul_le_mul_of_nonpos_right h1 h).trans_eq (one_mul _))

theorem balanced_iff_unit (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (F : M → ℝ) :
    Balanced hd hJ hw F ↔ normalizedIntegral hd hJ hw (fun x => Real.exp (F x)) = 1 := by
  rw [normalized_exp,div_eq_iff (totalVolume_pos hd hn hJ hw).ne',one_mul]
  rfl

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

theorem normalized_classical_mass (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (a : PotentialCover J ωg) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hF : Continuous F) {b : ℝ} (hs : solution n hw hw u F b)
    (hi : normalizedIntegral hd hJ hw (fun x => Real.exp (F x)) = 1) :
    0 < totalVolume hd hJ hw ∧
      totalVolume hd hJ hw = Real.exp b * totalVolume hd hJ hw ∧
      Real.exp b = 1 ∧ b = 0 := by
  have hpos := totalVolume_pos hd hn hJ hw
  have hm : mass hd hJ hw F = totalVolume hd hJ hw :=
    (balanced_iff_unit hd hn hJ hw F).mpr hi
  have he := mass_classical hd hn hJ (potential_nijenhuis a hJ) hw hg hcl hF hs
  rw [mass_shift,hm] at he
  have hb : Real.exp b = 1 := mul_right_cancel₀ hpos.ne' (he.trans (one_mul _).symm)
  exact ⟨hpos,he.symm,hb,Real.exp_injective (hb.trans Real.exp_zero.symm)⟩

end MAKH.KahlerMass
