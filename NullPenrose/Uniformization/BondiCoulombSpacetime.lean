module

public import NullPenrose.Uniformization.BondiCoulombForms

/-!
# Spacetime Hodge identity in a null frame

The oriented null tetrad computes the area determinant on each
screen. This identifies the two closed forms on all tangential pairs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Coulomb

open Real Rest Rest.Affine


open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.Characteristic NullPenrose.ShearedFit
open Rest.Affine.Transport
open FG.GaussianEnd.Warped.Charged
open Collar (Tan horizontal)
open Matrix
namespace Model

variable (D : Model)

lemma area_det (a b : Fin 4 → ℝ) :
    (Matrix.of ![a,b,![1,0,0,0],![0,1,0,0]]).det = a 2*b 3-a 3*b 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three,Matrix.submatrix,Fin.sum_univ_succ,
    show Fin.succAbove (1:Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2:Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (3:Fin 4) 2 = 2 from rfl]
  ring

lemma volume_l_n {T : Tetrad} {G : Gaussian.Raw} {z : Event} (h : T.Valid G z)
    (a b : Event) :
    T.vol G z a b T.l T.n = G.g z a T.u * G.g z b T.v - G.g z a T.v * G.g z b T.u := by
  have hl : T.coords G z T.l = ![1,0,0,0] := by
    simp [Tetrad.coords,h.ln,h.ll,h.lu,h.lv]
  have hn : T.coords G z T.n = ![0,1,0,0] := by
    simp [Tetrad.coords,h.nn,h.nl,h.nu,h.nv]
  rw [Tetrad.vol,Tetrad.rows,hl,hn,area_det]
  rfl

variable {r : ℝ} (hr : D.a < r) {x : Sph} {u v : V3}
  (F : SachsGraph.Dyad x (SachsGraph.metric D.fields r (pt x)) u v)
  (ho : crossProduct u v = pt x)

include hr in
lemma sphere_pair {a : Event} (ha : Tan (pt x) a) (w : V3) :
    D.metric.g (point r x) a (horizontal (r⁻¹ • w)) = r * (a.2.2 ⬝ᵥ w) := by
  rw [D.metric_eq (z := point r x) hr.le _ _ ((dotProduct_comm _ _).trans ha)]
  have hp := D.positive.trans hr
  simp only [point,horizontal,mul_zero,sub_zero,dotProduct_smul,smul_eq_mul,zero_add]
  field_simp

local notation "z" => point r x
local notation "T" => Light.dyadFrame D.metric r x u v
local notation "G" => Light.freeze (D.restriction.regular.cut hr x)

include F ho in
lemma volume {a b : Event} (ha : Tan (pt x) a) (hb : Tan (pt x) b) :
    (T).vol (G) (z) a b (T).l (T).n =
      r^2*(pt x ⬝ᵥ (a.2.2 ⨯₃ b.2.2)) := by
  have ht := Light.valid D.restriction hr F
  rw [volume_l_n ht,Light.freeze_eq _ ha ht.hu,Light.freeze_eq _ hb ht.hv,
    Light.freeze_eq _ ha ht.hv,Light.freeze_eq _ hb ht.hu]
  simp only [Light.dyadFrame,D.sphere_pair hr ha,D.sphere_pair hr hb]
  have he := cross_dot_cross a.2.2 b.2.2 u v
  rw [ho,dotProduct_comm _ (pt x)] at he
  rw [he]
  ring

lemma n_snd (y : Event) : (D.metric.n y).2.1 = 1 := by
  simp [Metric.n,Metric.N,metric]

lemma radial_pair (r : ℝ) (x : Sph) (u v : V3) :
    D.W.F (point r x) (Light.dyadFrame D.metric r x u v).l
      (Light.dyadFrame D.metric r x u v).n = D.value r := by
  rw [D.W_eq]
  simp [Light.dyadFrame,point,Collar.ell,D.n_snd]

lemma electric_horizontal (y a : Event) (u : V3) :
    D.W.F y a (horizontal u) = 0 := by simp [D.W_eq,horizontal]

include F ho in
lemma hodge {a b : Event} (ha : Tan (pt x) a) (hb : Tan (pt x) b) :
    D.U.F (z) a b = -D.W.dual (T) (G) (z) a b := by
  have ht := Light.valid D.restriction hr F
  rw [D.W.minors a b ht ht,D.radial_pair]
  rw [D.volume hr F ho ha hb]
  simp only [Light.dyadFrame,D.electric_horizontal,mul_zero,sub_zero,zero_sub,neg_neg,
    D.U_eq,point,value,D.radius_eq hr.le]
  have hp := D.positive.trans hr
  field_simp

lemma g_ell (r : ℝ) (x : Sph) (b : Event) :
    D.metric.g (point r x) ell b = -b.2.1 := by
  have he : D.metric.screenPart (point r x) ell = 0 := by simp [Metric.screenPart,ell]
  rw [Metric.g,he,D.hForm]
  change -1 * (_ * ell.2.1 * _ + ell.1 * b.2.1 + ell.2.1 * _) + _ = _
  simp [ell]

include hr in
lemma current (x : Sph) : D.metric.current r x = D.energy r • ell := by
  have hJ : D.metric.ricciLA r x = 0 :=
    funext fun i => (D.restriction.mixed _ hr x i).symm
  have hj : D.metric.ricciLL r x = 0 := (D.restriction.outgoing _ hr x).symm.trans (mul_zero _)
  have he : D.metric.einsteinLN r x = D.energy r := (D.restriction.incoming _ hr x).symm
  have hw : D.metric.transverseCurrent r x = 0 := by
    ext i
    simp [Metric.transverseCurrent,hJ,Metric.liftForm]
  rw [Metric.current,hj,he,hw,zero_smul,add_zero,show angular (0:V3) = 0 by rfl,
    smul_zero,add_zero]

lemma contracted (r : ℝ) (x : Sph) (u v : V3) (b : Event) :
    Light.contracted D.metric D.W (Light.dyadFrame D.metric r x u v) (point r x) b =
      D.energy r * b.2.1 := by
  have he : (Light.dyadFrame D.metric r x u v).l = ell := rfl
  rw [Light.contracted,he,D.g_ell]
  simp only [Tetrad.trace,EM.TwoForm.product,Tetrad.contract,D.W_eq,Light.dyadFrame,
    point,D.n_snd,ell,Collar.ell,horizontal,mul_zero,zero_mul,sub_zero,mul_one,one_mul,
    sub_self,zero_sub]
  have hw := D.radius_pos r
  unfold value energy
  field_simp
  ring

include hr in
lemma electrovac (x : Sph) (u v : V3) (b : Event) :
    Light.contracted D.metric D.W (Light.dyadFrame D.metric r x u v) (point r x) b =
      -D.metric.g (point r x) (D.metric.current r x) b := by
  rw [D.contracted,D.current hr,Metric.g_smul,D.g_ell]
  ring

theorem physical : Light.Physical D.restriction D.W D.U := by
  refine ⟨fun _ _ _ => D.W_closed _,fun _ _ x => D.U_closed (pt_dot_self x),
    ?_,?_,D.U_scaled,D.W_scaled⟩
  · intro r hr x u v F ho a b ha hb
    exact D.hodge hr F ho ha hb
  intro r hr x u v _ _ b _
  exact (D.electrovac hr x u v b).le

end Model

end Coulomb
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
