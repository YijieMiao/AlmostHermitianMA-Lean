module
public import DiniEndpoint.ABDetFirst
public import MAKH.OrbitCentral

/-! The linearization in the exponential chart and the logarithmic
Rayleigh support. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

theorem directional_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiffAt ℝ 2 f 0) (X : V) :
    deriv (fun t : ℝ => f (t • X)) 0 = fderiv ℝ f 0 X ∧
    deriv (deriv (fun t : ℝ => f (t • X))) 0 = Jet.d2 f 0 X X := by
  constructor
  · simpa only [one_smul,Function.comp_def] using ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).smul_const X) (by simp)).deriv
  · simpa only [zero_add,Jet.d2] using Chart.deriv_deriv_line hf X

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u v : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)

def op (P : DiagonalGauge n J ωg u F x) (f : Tx → ℝ) (i : Fin n) : ℝ :=
  (Jet.d2 f 0 (P.col i) (P.col i) + Jet.d2 f 0 (J x (P.col i)) (J x (P.col i)) +
    fderiv ℝ f 0 (TwoPoint.raw J x (P.col i) (P.col i)))/2

def W (P : DiagonalGauge n J ωg u F x) (f : Tx → ℝ) (i : Fin n) : ℝ :=
  ((fderiv ℝ f 0 (P.col i))^2 + (fderiv ℝ f 0 (J x (P.col i)))^2)/2

def L (P : DiagonalGauge n J ωg u F x) (f : Tx → ℝ) : ℝ :=
  ∑ i, (P.g i)⁻¹ * P.op f i

def energy (P : DiagonalGauge n J ωg u F x) (f : Tx → ℝ) : ℝ :=
  ∑ i, (P.g i)⁻¹ * P.W f i

def mass (P : DiagonalGauge n J ωg u F x) : ℝ := ∑ i, (P.g i)⁻¹

theorem op_base (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (i : Fin n) :
    let X := P.col i
    let Y := J x X
    P.op (base (I:=I₀) v x) i =
      (H v x X X + H v x Y Y + mvfderiv I₀ v x (TwoPoint.raw J x X X))/2 := by
  simp only [op,(Profile.central_jet hv x _).1,(Profile.central_jet hv x _).2]

theorem W_base (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (i : Fin n) :
    P.W (base (I:=I₀) v x) i =
      ((mvfderiv I₀ v x (P.col i))^2 + (mvfderiv I₀ v x (J x (P.col i)))^2)/2 := by
  simp only [W,(Profile.central_jet hv x _).1]

theorem op_solution (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (i : Fin n) :
    P.op (base (I:=I₀) u x) i = P.g i - 1 := by
  have h := (P.projected hJ (hu.of_le (by simp)) hg i i).self_of_nhds.1
  rw [P.diag,Matrix.diagonal_apply_eq,Complex.ofReal_re,ite_eq_left rfl,polarDrift_diag] at h
  unfold Y at h
  rw [X_center] at h
  rw [P.op_base hu]
  linarith only [h]

theorem L_solution (hJ : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    P.L (base (I:=I₀) u x) = n - P.mass := by
  simp only [L,mass,P.op_solution hJ hg hu,mul_sub,mul_one,
    inv_mul_cancel₀ (P.pos _).ne',Finset.sum_sub_distrib]
  simp

theorem log_entry (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : Normal (I:=I₀) x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Spectrum (moving u N.frame 0) ι)
    (hl : 0 < s.l s.k) (i : Fin n) :
    let l := s.l s.k
    let V := s.e s.k
    let T := fderiv ℝ (moving u N.frame) 0
    let q := fun a => Real.log (s.support (moving u N.frame) a)
    let X := P.col i
    let Y := J x X
    P.W q i = ‖s.xi T X Y‖^2 / l^2 ∧
    P.op q i = P.principal N V i/l + U l s.transverse (s.d T X Y) - ‖s.xi T X Y‖^2 / l^2 := by
  intro l V T q X Y
  have hq : ContDiffAt ℝ 2 q 0 :=
    ((s.support_smooth (moving_smooth hu N.pos N.smooth)).log
      (by rw [s.support_zero]; exact hl.ne')).of_le (by simp)
  have h (Z : Tx) := log_formula hu N.pos N.smooth s hl Z
  have h₁ := h X
  have h₂ := h Y
  have h₃ := (h (TwoPoint.raw J x X X)).1
  have hj (Z : Tx) := directional_jet hq Z
  dsimp only [q] at hj h₁ h₂ h₃
  rw [(hj X).1,(hj X).2] at h₁
  rw [(hj Y).1,(hj Y).2] at h₂
  rw [(hj _).1] at h₃
  simp only [X,Y] at h₁ h₂ h₃
  unfold W op principal q Y X
  rw [h₁.1,h₂.1,h₁.2,h₂.2,h₃,s.gain_row,Spectrum.xi,thirdRow_norm]
  unfold l V T
  constructor <;> ring

end DiagonalGauge
end MAKH.AB
