module

public import NullPenrose.Characteristic.GaugeInput

/-!
# The normalized transverse null vector

The angular derivative of the new affine time creates a shift in
the conjugate null direction. Raising the time derivative with the
induced metric gives the shift, and its squared length fixes the
longitudinal component.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Input

variable (I : Input)

def β (z : Base) (v : V3) := fderiv ℝ I.τ z (0,v)
def shift (z : Base) := invQ I.A.screen z (read (I.β z))
def drift (z : Base) : Event := (I.β z (I.shift z) / 2, 1, I.ψ z.2 (I.shift z))
def n (z : Base) : Event := (I.α z)⁻¹ • I.drift z
def E (z : Base) (a : Event) : Event := (fderiv ℝ I.τ z (foot a), 0, I.ψ z.2 a.2.2)
def L (z : Base) (a : Event) : Event := I.E z a + a.2.1 • I.n z

lemma β_linear (z : Base) : IsLinearMap ℝ (I.β z) := by
  constructor
  · intro a b
    have h : (0,a+b) = ((0,a) : Base) + (0,b) := by simp
    rw [β,h,map_add]
    rfl
  · intro r a
    have h : (0,r • a) = r • ((0,a) : Base) := by simp
    rw [β,h,map_smul]
    rfl

lemma τ_split (z : Base) (a : Event) :
    fderiv ℝ I.τ z (foot a) = a.1 * I.α z + I.β z a.2.2 := by
  rw [show foot a = a.1 • ((1,0) : Base) + (0,a.2.2) by simp [foot],
    map_add,map_smul,smul_eq_mul,← I.τ_rate]
  rfl

lemma shift_C4 : ContDiff ℝ 4 I.shift :=
  (invQ_C4 I.A.screen).clm_apply (contDiff_pi.mpr fun _ =>
    (I.τ_C5.fderiv_right (by norm_num)).clm_apply contDiff_const)

lemma drift_C4 : ContDiff ℝ 4 I.drift :=
  (((I.τ_C5.fderiv_right (by norm_num)).clm_apply
    (contDiff_const.prodMk I.shift_C4)).div_const _).prodMk
    (contDiff_const.prodMk ((I.ψ_C4.comp contDiff_snd).clm_apply I.shift_C4))

lemma n_C4 : ContDiff ℝ 4 I.n :=
  ((I.α_C5.of_le (by norm_num)).inv (fun z => (I.α_pos z).ne')).smul I.drift_C4

lemma E_C4 {a : Base → Event} (h : ContDiff ℝ 4 a) :
    ContDiff ℝ 4 (fun z => I.E z (a z)) :=
  ((I.τ_C5.fderiv_right (by norm_num)).clm_apply (h.fst.prodMk h.snd.snd)).prodMk
    (contDiff_const.prodMk ((I.ψ_C4.comp contDiff_snd).clm_apply h.snd.snd))

lemma L_C4 {a : Base → Event} (h : ContDiff ℝ 4 a) :
    ContDiff ℝ 4 (fun z => I.L z (a z)) := (I.E_C4 h).add (h.snd.fst.smul I.n_C4)

lemma L_add (z : Base) (a b : Event) : I.L z (a+b) = I.L z a + I.L z b := by
  have he : foot (a+b) = foot a + foot b := rfl
  have hf : I.E z (a+b) = I.E z a + I.E z b := by simp [E,he]
  rw [L,L,L,hf,Prod.snd_add,Prod.fst_add,add_smul]
  abel

lemma L_smul (z : Base) (r : ℝ) (a : Event) : I.L z (r • a) = r • I.L z a := by
  have he : foot (r • a) = r • foot a := rfl
  have hf : I.E z (r • a) = r • I.E z a := by simp [E,he]
  rw [L,L,hf,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_add,smul_smul]

lemma L_ell (z : Base) : I.L z ell = I.α z • ell := by
  rw [L,E,I.τ_split]
  have h : I.β z 0 = 0 := (I.β_linear z).map_zero
  simp [ell,h]

lemma L_other (z : Base) : I.L z other = I.n z := by
  rw [L,E,show foot other = 0 from rfl]
  simp [other]

variable {I} {z : Base}

lemma shift_tan (hx : z.2 ∈ S2) : I.shift z ⬝ᵥ z.2 = 0 := (invQ_plane _ hx).tangent _

lemma drift_tan (hx : z.2 ∈ S2) : Tan (I.φ z.2) (I.drift z) :=
  I.ψ_tan hx (shift_tan hx)

lemma n_tan (hx : z.2 ∈ S2) : Tan (I.φ z.2) (I.n z) := by
  unfold Tan
  rw [n,Prod.smul_snd,Prod.smul_snd,smul_dotProduct,show (I.drift z).2.2 ⬝ᵥ I.φ z.2 = 0 from
    drift_tan hx,smul_zero]

lemma L_tan (hx : z.2 ∈ S2) {a : Event} (ha : Tan z.2 a) : Tan (I.φ z.2) (I.L z a) := by
  unfold Tan
  rw [L,E,Prod.snd_add,Prod.snd_add,Prod.smul_snd,Prod.smul_snd,add_dotProduct,
    smul_dotProduct,I.ψ_tan hx ha,show (I.n z).2.2 ⬝ᵥ I.φ z.2 = 0 from n_tan hx,
    smul_zero,add_zero]

variable (hz : z ∈ tube I.A.screen.T)
include hz

lemma shift_pair {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    I.A.screen.q z (I.shift z) ⬝ᵥ u = I.β z u := by
  rw [shift, invQ_pair hz _ hu, read_dot _ (I.β_linear z)]

lemma block_pair (s t r k : ℝ) {u v : V3} (hu : u ⬝ᵥ z.2 = 0) (hv : v ⬝ᵥ z.2 = 0) :
    I.M.g (I.center z) (s,t,I.ψ z.2 u) (r,k,I.ψ z.2 v) =
      -(s*k+t*r) + I.A.screen.q z v ⬝ᵥ u := by
  have he (s t : ℝ) (v : V3) : (s,t,v) = s • ell + t • other + horizontal v :=
    decomp (s,t,v)
  have h₁ (v : V3) : I.M.g (I.center z) (horizontal v) ell = 0 :=
    by rw [I.M.symm,(split hz).hl]; exact neg_zero
  have h₂ (v : V3) : I.M.g (I.center z) (horizontal v) other = 0 :=
    by rw [I.M.symm,(split hz).hn]; exact neg_zero
  conv_lhs => rw [he s t]
  rw [map_add,map_add,map_smul,map_smul,add_apply,add_apply,smul_apply,smul_apply,
    (split hz).hl,(split hz).hn,he r k,map_add,map_add,map_smul,map_smul,h₁,h₂,
    screen_eq hz hu hv]
  simp [ell,other,horizontal]
  ring

lemma n_null : I.M.g (I.center z) (I.n z) (I.n z) = 0 := by
  have h : I.M.g (I.center z) (I.drift z) (I.drift z) = 0 := by
    rw [drift,block_pair hz _ _ _ _ (shift_tan hz.1) (shift_tan hz.1),
      shift_pair hz (shift_tan hz.1)]
    ring
  simp [n,h]

lemma E_n (a : Event) (ha : Tan z.2 a) : I.M.g (I.center z) (I.E z a) (I.n z) = -a.1 := by
  rw [E,n,drift,map_smul,smul_eq_mul,block_pair hz _ _ _ _ ha (shift_tan hz.1),shift_pair hz ha,
    I.τ_split]
  have hp := I.α_pos z
  field_simp
  ring

lemma E_E (a b : Event) (ha : Tan z.2 a) (hb : Tan z.2 b) :
    I.M.g (I.center z) (I.E z a) (I.E z b) = I.A.screen.q z b.2.2 ⬝ᵥ a.2.2 := by
  rw [E,E,block_pair hz _ _ _ _ ha hb]
  ring

lemma L_pair {a b : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) :
    I.M.g (I.center z) (I.L z a) (I.L z b) =
      -(a.1 * b.2.1 + a.2.1 * b.1) + I.A.screen.q z b.2.2 ⬝ᵥ a.2.2 := by
  simp only [L,map_add,map_smul,add_apply,smul_apply,
    E_E hz _ _ ha hb,E_n hz _ ha,I.M.symm _ (I.n z) (I.E z b),E_n hz _ hb,n_null hz]
  simp only [smul_eq_mul]
  ring

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
