module

public import MAKH.Projection
public import MAKH.Center
public import MAKH.WedgeBase

@[expose] public section

/-! Differential operators on the universal cover of the flat complex torus.
The inverse metric contributes the factors 1/2 in real coordinates.
The complex Hessian is the same ddc projection as in §2, without assuming
a formula for the complex Hessian of a single-factor potential. -/

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace MAKH.Flat

abbrev Plane := ℝ × ℝ
abbrev Cover (n : ℕ) := Fin n → Plane

variable {n : ℕ}

def axisX : Plane := (1,0)
def axisY : Plane := (0,1)
def component (i : Fin n) : Cover n →L[ℝ] Plane := ContinuousLinearMap.proj i

def rot : Plane →L[ℝ] Plane :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

def complexJ (n : ℕ) : Cover n →L[ℝ] Cover n :=
  ContinuousLinearMap.pi fun i => rot.comp (component i)

theorem complexJ_apply (X : Cover n) (i : Fin n) :
    complexJ n X i = (-(X i).2,(X i).1) := rfl

theorem complexJ_sq (X : Cover n) : complexJ n (complexJ n X) = -X := by
  ext i <;> simp [complexJ_apply]

def Hess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) :=
  fderiv ℝ (fderiv ℝ f) x

def planeB (f : Plane → ℝ) (x : Plane) : ℝ :=
  laplacian (fun s t => f (s,t)) x.1 x.2 / 4

theorem d2_at_offset (f : ℝ → ℝ) (a : ℝ) :
    deriv (deriv (fun t => f (a+t))) 0 = deriv (deriv f) a := by
  have he : deriv (fun t => f (a+t)) = fun t => deriv f (a+t) :=
    funext fun t => deriv_comp_const_add f a t
  rw [he, deriv_comp_const_add, add_zero]

theorem planeB_eq {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x : Plane) :
    planeB f x = (Hess f x axisX axisX + Hess f x axisY axisY) / 4 := by
  have h₁ := Chart.deriv_deriv_line (hf.contDiffAt (x := x)) axisX
  have h₂ := Chart.deriv_deriv_line (hf.contDiffAt (x := x)) axisY
  have hu : (fun t : ℝ => f (x + t • axisX)) = fun t => f (x.1+t,x.2) := by
    funext t
    congr 1
    ext <;> simp [axisX]
  have hv : (fun t : ℝ => f (x + t • axisY)) = fun t => f (x.1,x.2+t) := by
    funext t
    congr 1
    ext <;> simp [axisY]
  rw [hu, d2_at_offset (fun t => f (t,x.2)) x.1] at h₁
  rw [hv, d2_at_offset (fun t => f (x.1,t)) x.2] at h₂
  unfold planeB laplacian Hess
  rw [h₁,h₂]

theorem planeB_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeB f) := by
  have h : ContDiff ℝ ∞ (Hess f) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  rw [funext (planeB_eq (hf.of_le (by simp)))]
  exact ((h.clm_apply contDiff_const |>.clm_apply contDiff_const).add
    (h.clm_apply contDiff_const |>.clm_apply contDiff_const)).div_const _

section Chain
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affine_d {f : F → ℝ} (hf : Differentiable ℝ f) (L : E →L[ℝ] F) (z : F) (x : E) :
    fderiv ℝ (fun u => f (z + L u)) x = (fderiv ℝ f (z + L x)).comp L :=
  ((hf _).hasFDerivAt.comp x ((L.hasFDerivAt).const_add z)).fderiv

theorem affine_Hess {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E →L[ℝ] F) (z : F)
    (x X Y : E) :
    Hess (fun u => f (z + L u)) x X Y = Hess f (z + L x) (L X) (L Y) := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiable_one
  have h := (hdf (z + L x)).hasFDerivAt.comp x (L.hasFDerivAt.const_add z)
  have he : fderiv ℝ (fun u => f (z + L u)) =
      fun a => (fderiv ℝ f (z + L a)).comp L :=
    funext (affine_d (hf.differentiable (by decide)) L z)
  unfold Hess
  rw [he]
  have ha := h.clm_comp (hasFDerivAt_const L x)
  simp only [Function.comp_def] at ha
  rw [ha.fderiv]
  simp

end Chain

theorem hess_plane (H : Plane →L[ℝ] Plane →L[ℝ] ℝ) (u v : Plane) :
    H u v = u.1 * v.1 * H axisX axisX + u.1 * v.2 * H axisX axisY +
      u.2 * v.1 * H axisY axisX + u.2 * v.2 * H axisY axisY := by
  have he (w : Plane) : w.1 • axisX + w.2 • axisY = w := by
    ext <;> simp [axisX,axisY]
  conv => lhs; rw [← he u, ← he v]
  simp only [map_add, map_smul, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring


theorem rotated_alt (H : Plane →L[ℝ] Plane →L[ℝ] ℝ) (u v : Plane) :
    -H u (rot v) - -H v (rot u) =
      (H axisX axisX + H axisY axisY) * (u.1*v.2-u.2*v.1) := by
  rw [hess_plane H u, hess_plane H v]
  change -(u.1 * -v.2 * _ + u.1 * v.1 * _ + u.2 * -v.2 * _ + u.2 * v.1 * _) -
    -(v.1 * -u.2 * _ + v.1 * u.1 * _ + v.2 * -u.2 * _ + v.2 * u.1 * _) = _
  ring

theorem ddc_single {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin n) (z : Plane)
    (X Y : Cover n) :
    Chart.ddc (fun _ => complexJ n) (fun u : Cover n => f (z + u i)) 0 X Y =
      4 * planeB f z * ((X i).1 * (Y i).2 - (X i).2 * (Y i).1) := by
  let v : Cover n → ℝ := fun u => f (z + component i u)
  have hc : ContDiff ℝ 2 v := hf.comp (contDiff_const.add (component i).contDiff)
  have hd (P Q : Cover n) :
      fderiv ℝ (Chart.dc (fun _ => complexJ n) v) 0 P Q = -Hess f z (P i) (rot (Q i)) := by
    have h := Chart.covariant_dc (0 : Cover n →L[ℝ] Cover n →L[ℝ] Cover n)
      (hc.contDiffAt (x := 0)) (differentiableAt_const (complexJ n)) P Q
    have h₂ := affine_Hess hf (component i) z 0 P (complexJ n Q)
    rw [map_zero,add_zero] at h₂
    simp [Chart.realHessian,Chart.covJ] at h
    exact h.trans (congrArg Neg.neg h₂)
  change Chart.ddc (fun _ => complexJ n) v 0 X Y = _
  rw [Chart.ddc,hd,hd,rotated_alt,planeB_eq hf]
  ring

/-- The real two-form 1/2 (ddᶜ u)¹¹ on all pairs of vectors. -/
theorem complex_single {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin n) (z : Plane)
    (X Y : Cover n) :
    Chart.complexHessian (fun _ => complexJ n) (fun u : Cover n => f (z + u i)) 0 X Y =
      (2 * planeB f z) * ((X i).1 * (Y i).2 - (X i).2 * (Y i).1) := by
  rw [Chart.complexHessian, Chart.type11, ddc_single hf, ddc_single hf,
    complexJ_apply, complexJ_apply]
  ring

def background (X Y : Cover n) : ℝ := torusPair (fun _ => 1) X Y

def relativeEntries (i : Fin n) (B : ℝ) (j : Fin n) : ℝ := if j = i then 1 + B else 1

theorem torusPair_add (i : Fin n) (B : ℝ) (X Y : Cover n) :
    torusPair (relativeEntries i B) X Y =
      background X Y + (2*B) * ((X i).1*(Y i).2 - (X i).2*(Y i).1) := by
  rw [← sub_eq_iff_eq_add', background, torusPair, torusPair, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp only [relativeEntries, ite_true]; ring
  · intro j _ hji
    simp [relativeEntries,hji]
  · simp

theorem form_single {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin n) (z : Plane)
    (X Y : Cover n) :
    background X Y +
      Chart.complexHessian (fun _ => complexJ n) (fun u : Cover n => f (z + u i)) 0 X Y =
      torusPair (relativeEntries i (planeB f z)) X Y := by
  rw [complex_single hf, torusPair_add]

end MAKH.Flat
