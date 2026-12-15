module

public import DiniEndpoint.ABRescaleChart
public import MAKH.FrameSmooth

/-! The matrix response to a single rescaled profile, including the
first-order term in the nonintegrable case. The formula is smooth all the
way to radius zero. -/

@[expose] public section
noncomputable section
open Matrix Set Module Bundle Metric Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.ABSharp
open MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def profileValue (J : E → E →L[ℝ] E) (o : E) (f : E → ℝ) (X Y : E) (q : ℝ × E) :=
  let z := o + q.1 • q.2
  let B := fderiv ℝ (fderiv ℝ f) q.2
  (B (J z X) Y - B X (J z Y)) / 2 +
    q.1 * fderiv ℝ f q.2 (direction (J z) (fderiv ℝ J z) X Y)

def response (J : E → E →L[ℝ] E) (o : E) (v : Fin n → E) (f : E → ℝ) (q : ℝ × E) : Mat :=
  Matrix.of fun i k =>
    ⟨profileValue J o f (v i) (J (o + q.1 • q.2) (v k)) q,
     profileValue J o f (v i) (v k) q⟩

variable {J : E → E →L[ℝ] E} {o : E} {f g : E → ℝ} {q : ℝ × E}

theorem smooth_response (v : Fin n → E)
    (hj : ContDiffAt ℝ ∞ J (o + q.1 • q.2)) (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (response J o v f) q := by
  let z := fun t : ℝ × E => o + t.1 • t.2
  have hz : ContDiffAt ℝ ∞ z q := contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd)
  have hJ := hj.comp q hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ J ∘ z) q :=
    (hj.fderiv_right (m:=∞) (by simp)).comp q hz
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ × E => fderiv ℝ f t.2) q :=
    (hf.contDiffAt.fderiv_right (m:=∞) (by simp)).comp q contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ × E => fderiv ℝ (fderiv ℝ f) t.2) q :=
    ((hf.contDiffAt.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).comp q contDiffAt_snd
  have hv (X : E) {Y : ℝ × E → E} (hy : ContDiffAt ℝ ∞ Y q) :
      ContDiffAt ℝ ∞ (fun t => profileValue J o f X (Y t) t) q := by
    have hx := hJ.clm_apply (contDiffAt_const (c:=X))
    have hy' := hJ.clm_apply hy
    have ha : ContDiffAt ℝ ∞ (fun t => direction (J (z t)) (fderiv ℝ J (z t)) X (Y t)) q :=
      contDiffAt_const.smul ((((hd.clm_apply hy).clm_apply contDiffAt_const).sub
        ((hd.clm_apply contDiffAt_const).clm_apply hy)).add
        (((hd.clm_apply hy').clm_apply hx).sub ((hd.clm_apply hx).clm_apply hy')))
    exact ((((h2.clm_apply hx).clm_apply hy).sub
      ((h2.clm_apply contDiffAt_const).clm_apply hy')).div_const 2).add
      (contDiffAt_fst.mul (h1.clm_apply ha))
  have he : response J o v f = fun t => ∑ i, ∑ k,
      (response J o v f t i k) • (Matrix.single i k (1:ℂ)) := by
    funext t
    ext i k
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [he]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => ?_
  suffices h : ContDiffAt ℝ ∞ (fun t => response J o v f t i k) q from h.smul contDiffAt_const
  have hr := hv (v i) (hJ.clm_apply (contDiffAt_const (c:=v k)))
  have hi := hv (v i) (contDiffAt_const (c:=v k))
  convert (Complex.ofRealCLM.contDiff.contDiffAt.comp q hr).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hi).mul (contDiffAt_const (c:=Complex.I))) using 1
  funext t
  exact (Complex.re_add_im (response J o v f t i k)).symm

def scaledProfile (o : E) (s : ℝ) (f : E → ℝ) (x : E) := s^2 * f (s⁻¹ • (x-o))

private theorem jet_lin {s : ℝ} (o : E) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : E → V) (x : E) :
      fderiv ℝ (fun y => g (s⁻¹ • (y-o))) x = s⁻¹ • fderiv ℝ g (s⁻¹ • (x-o)) := by
  simp only [sub_eq_add_neg]
  rw [fderiv_comp_add_right (f:=fun y => g (s⁻¹ • y)),fderiv_comp_smul]

theorem scaled_jets {s : ℝ} (hs : 0 < s) (o : E) (f : E → ℝ) (x : E) :
    fderiv ℝ (scaledProfile o s f) x = s • fderiv ℝ f (s⁻¹ • (x-o)) ∧
    fderiv ℝ (fderiv ℝ (scaledProfile o s f)) x =
      fderiv ℝ (fderiv ℝ f) (s⁻¹ • (x-o)) := by
  have hp : scaledProfile o s f = s^2 • (fun y => f (s⁻¹ • (y-o))) := rfl
  have hd : fderiv ℝ (scaledProfile o s f) = s • (fun y => fderiv ℝ f (s⁻¹ • (y-o))) := by
    rw [hp,fderiv_const_smul_field]
    funext y
    rw [Pi.smul_apply,jet_lin o f,smul_smul,show s^2*s⁻¹ = s by field_simp,Pi.smul_apply]
  rw [hd,fderiv_const_smul_field (𝕜:=ℝ) (f:=fun y => fderiv ℝ f (s⁻¹ • (y-o))) s,
    Pi.smul_apply,Pi.smul_apply,jet_lin o (fderiv ℝ f),smul_inv_smul₀ hs.ne']
  exact ⟨rfl,rfl⟩

theorem profile_response {s : ℝ} (hs : 0 < s) (y : E) (v : Fin n → E)
    (hj : DifferentiableAt ℝ J (o+s • y)) (hj' : ∀ X, J (o+s • y) (J (o+s • y) X) = -X)
    (hf : ContDiff ℝ ∞ f) :
    entries (J (o+s • y)) (localForm J 0 (scaledProfile o s f) (o+s • y)) v =
      response J o v f (s,y) := by
  have hp : ContDiffAt ℝ 2 (scaledProfile o s f) (o+s • y) := by
    unfold scaledProfile
    exact ((contDiff_const.mul (hf.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)))).of_le
      (by simp)).contDiffAt
  obtain ⟨h1,h2⟩ := scaled_jets hs o f (o+s • y)
  rw [add_sub_cancel_left,inv_smul_smul₀ hs.ne'] at h1 h2
  ext i k
  simp only [entries,response,of_apply,localForm_apply,Pi.zero_apply,_root_.zero_apply,zero_add,
    split_hessian hp hj hj',profileValue,h1,h2,
    _root_.smul_apply,smul_eq_mul]


end MAKH.ABSharp
