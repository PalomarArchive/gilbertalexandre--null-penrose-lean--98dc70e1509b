module

public import NullPenrose.Characteristic.MaxwellSource

/-!
# Electromagnetic trace in affine levels

The magnetic density and the two angular components of the outgoing
radiation are extracted without choosing a global angular frame.
No restriction is placed on the radial ambient kernel of the two-form.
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

namespace EM

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace TwoForm

variable (W : TwoForm)

def basis (i : Fin 3) : V3 := Pi.single i 1

def axial (z : Base) : V3 :=
  ![W.F (atH z) (horizontal (basis 1)) (horizontal (basis 2)),
    W.F (atH z) (horizontal (basis 2)) (horizontal (basis 0)),
    W.F (atH z) (horizontal (basis 0)) (horizontal (basis 1))]

def density (z : Base) := W.axial z ⬝ᵥ z.2

def electric (z : Base) := W.F (atH z) ell other

def wave (z : Base) := Affine.read (fun v => W.F (atH z) ell (horizontal v))

def radiation (z : Base) := tproj z.2 (W.wave z)

def current (z : Base) := crossProduct (W.radiation z) z.2

lemma axial_C2 : ContDiff ℝ 2 W.axial := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> exact (W.component _ _).comp atH_smooth

lemma density_C2 : ContDiff ℝ 2 W.density := contDiff_dot W.axial_C2 contDiff_snd

lemma electric_C2 : ContDiff ℝ 2 W.electric := (W.component _ _).comp atH_smooth

lemma wave_C2 : ContDiff ℝ 2 W.wave := contDiff_pi.mpr fun _ =>
  (W.component _ _).comp atH_smooth

lemma radiation_C2 : ContDiff ℝ 2 W.radiation := contDiff_tproj contDiff_snd W.wave_C2

lemma current_C2 : ContDiff ℝ 2 W.current :=
  crossBL.isBoundedBilinearMap.contDiff.comp (W.radiation_C2.prodMk contDiff_snd)

lemma wave_dot (z : Base) (v : V3) : W.wave z ⬝ᵥ v = W.F (atH z) ell (horizontal v) :=
  Affine.read_dot _ ⟨fun a b => by rw [horizontal_add,map_add],
    fun c a => by rw [horizontal_smul,map_smul]⟩ _

lemma radiation_dot {z : Base} {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    W.radiation z ⬝ᵥ v = W.F (atH z) ell (horizontal v) := by
  rw [radiation,tproj_dot_tan hv,W.wave_dot]

lemma current_dot (z : Base) (v : V3) :
    W.current z ⬝ᵥ v = W.F (atH z) ell (horizontal (crossProduct z.2 v)) := by
  rw [current,dotProduct_comm,← triple, triple_swap12,triple_swap23,neg_neg,triple]
  exact W.radiation_dot (cross_self_dot _ _)

lemma horizontal_decomp (v : V3) :
    horizontal v = v 0 • horizontal (basis 0) + v 1 • horizontal (basis 1) +
      v 2 • horizontal (basis 2) := by
  rw [← horizontal_smul,← horizontal_smul,← horizontal_smul,← horizontal_add,← horizontal_add]
  congr 1
  ext i
  fin_cases i <;> simp [basis]

lemma angular (z : Base) (a b : V3) :
    W.F (atH z) (horizontal a) (horizontal b) = W.axial z ⬝ᵥ crossProduct a b := by
  rw [horizontal_decomp a,horizontal_decomp b]
  rw [← triple,triple_apply]
  simp only [axial,
    map_add,map_smul,add_apply,smul_apply,smul_eq_mul,W.self,
    W.skew _ (horizontal (basis 0)) (horizontal (basis 2)),
    W.skew _ (horizontal (basis 2)) (horizontal (basis 1)),
    W.skew _ (horizontal (basis 1)) (horizontal (basis 0))]
  simp
  ring

lemma density_eq (s θ φ : ℝ) :
    W.density (s,nVec θ φ) =
      W.F (atH (s,nVec θ φ)) (horizontal (eθ θ φ)) (horizontal (eφ θ φ)) := by
  rw [angular,eθ_cross_eφ]
  rfl

def field (S : ScreenMetric) : RN.Maxwell.Field where
  p := W.electric
  b z := W.density z / S.volume z
  t := W.radiation
  hp := W.electric_C2.continuous
  hb := W.density_C2.continuous.div S.volume_C4.continuous (fun z => (S.volume_pos z).ne')
  ht := W.radiation_C2
  tangent _ hz := tproj_tangent hz _

lemma magnetic (S : ScreenMetric) (z : Base) :
    S.volume z * (W.field S).b z = W.density z :=
  mul_div_cancel₀ _ (S.volume_pos z).ne'

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
