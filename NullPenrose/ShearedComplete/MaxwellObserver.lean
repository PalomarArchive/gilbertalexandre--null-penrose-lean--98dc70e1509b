module

public import NullPenrose.ShearedComplete.MaxwellCarried

/-!
# Maxwell fields in the new sky
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Gauge

open Observer

variable (O : Observer)

open NullPenrose.ShearedFit.RN.Maxwell.Field

variable (S : Physical)
variable (D : Field)

lemma push_smooth {v : Screen.Base → V3} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (O.push v) :=
  (O.U_C2.comp (O.x_C2.comp contDiff_snd)).clm_apply (hv.comp O.back_C2)

lemma push_tan {v : Screen.Base → V3} (hv : ∀ z, z.2 ∈ S2 → v z ⬝ᵥ z.2 = 0)
    (z : Screen.Base) (hz : z.2 ∈ S2) : O.push v z ⬝ᵥ z.2 = 0 := by
  have hx := O.xp hz
  have he : O.U (O.x z.2) (O.x z.2) = z.2 := (O.normal hx).trans (O.yx hz)
  conv_lhs => rhs; rw [← he]
  rw [push,O.orthogonal hx]
  exact hv (O.back z) hx

def field : Field where
  p := carried O S D.p (current (D.star S))
  b := carried O S D.b (current D.t)
  t := O.push D.t
  hp := continuous_carried O S D.hp (Horizon.cross_smooth (D.smooth_star S) contDiff_snd)
  hb := continuous_carried O S D.hb (Horizon.cross_smooth D.ht contDiff_snd)
  ht := push_smooth O D.ht
  tangent := push_tan O D.tangent

lemma push_n (v : Screen.Base → V3) (η : Angle) (s : ℝ) :
    O.push v (s,n η) = O.U (n (O.source η)) (v (s/O.factor η,n (O.source η))) := by
  rw [push,O.back_eq,O.x_eq]

lemma frame_push (v : Screen.Base → V3) (η : Angle) (s : ℝ) :
    let ω := O.source η
    let t := s/O.factor η
    frame (O.physical S) η s (O.push v (s,n η)) =
      O.factor η • Turn.vec (O.angle η) (frame S ω t (v (t,n ω))) := by
  dsimp only [Field.frame]
  rw [push_n,O.project_eq]
  change P (E (O.ray S.toPolar η) s) _ = _
  rw [ray,Tilt.matrix,Optics.P_scale,Turn.vec_P]

def J (p : Plane) : Plane := ![-p 1,p 0]

lemma turn_J (a r : ℝ) (v : Plane) :
    J (r • Turn.vec a v) = r • Turn.vec a (J v) := by
  ext i
  fin_cases i
  · change -(r * Turn.vec a v 1) = r * Turn.vec a (J v) 0
    rw [Turn.vec_one,Turn.vec_zero]
    simp only [J,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · change r * Turn.vec a v 0 = r * Turn.vec a (J v) 1
    rw [Turn.vec_one,Turn.vec_zero]
    simp only [J,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

lemma frame_star (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    frame S ω s (D.star S (s,n ω)) = J (frame S ω s (D.t (s,n ω))) :=
  D.project_star S ω hs

theorem star_push (η : Angle) {s : ℝ} (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    (field O S D).star (O.physical S) (s,n η) = O.push (D.star S) (s,n η) := by
  refine frame_inj (O.physical S) η hs.1 (Horizon.turn_tan _ _)
    (push_tan O (fun _ _ => Horizon.turn_tan _ _) (s,n η) (n_unit η)) ?_
  rw [frame_star _ _ η hs]
  change J (frame (O.physical S) η s (O.push D.t (s,n η))) = _
  rw [frame_push,frame_push,turn_J,frame_star S D _ (O.segment S.toPolar η hs)]

lemma cross_map {x : V3} {u v : V3} (h : Frame u v x) (z : V3) :
    crossProduct (O.U x z) (O.y x) = O.U x (crossProduct z x) := by
  have hf : Frame (O.U x u) (O.U x v) (O.y x) := Lift.frame O.unit O.t h
  rw [← cross_anticomm (O.y x),← cross_anticomm x,map_neg]
  congr 1
  refine (hf.decomp _).trans (Eq.trans ?_ (hf.decomp _).symm)
  rw [Horizon.turn_left hf,Horizon.turn_right hf,Horizon.turn_tan,O.orthogonal h.hxx,
    O.orthogonal h.hxx,O.orthogonal h.hxx,O.orthogonal h.hxx,← O.normal h.hxx,
    O.orthogonal h.hxx,Horizon.turn_left h,Horizon.turn_right h,Horizon.turn_tan]

theorem push_cross (v : Screen.Base → V3) (η : Angle) (s : ℝ) :
    current (O.push v) s (n η) = pushed O (current v) s (n η) := by
  have hx := n_unit (O.source η)
  rw [current,push_n,← O.y_eq η,push_y O _ hx]
  exact cross_map O (axes_frame (O.source η)) _

theorem div_eq {v w : Screen.Base → V3} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    {s : ℝ}
    (he : ∀ η : Angle, s < (O.physical S).T (n η) → v (s,n η) = O.push w (s,n η))
    (η : Angle) (ht : s < (O.physical S).T (n η)) :
    divZS (current v) s η = divZS (pushed O (current w)) s η := by
  refine divS_cap (current_smooth hv s)
    (push_C1 O (F := current w) (Horizon.cross_smooth hw contDiff_snd) s)
    (O.physical S).time.continuous ?_ (θ := η.1) (φ := η.2) ht
  intro θ φ hx
  change current v s (n (θ,φ)) = _
  rw [current,he (θ,φ) hx]
  exact push_cross O w (θ,φ) s

theorem closed_electric (h : D.Equations S) (η : Angle) (s : ℝ) (hs : 0 < s)
    (ht : s < (O.physical S).T (sky η)) :
    HasDerivAt (fun t => density (O.physical S) (field O S D).p t (sky η))
      (divZS (current ((field O S D).star (O.physical S))) s η) s := by
  have he (p : Angle) (hp : s < (O.physical S).T (n p)) :
      (field O S D).star (O.physical S) (s,n p) = O.push (D.star S) (s,n p) :=
    star_push O S D p ⟨hs.le,by rw [(O.physical S).graph p]; exact hp.le⟩
  rw [div_eq O S ((field O S D).smooth_star _) (D.smooth_star S) he η ht]
  exact closed O S (F := current (D.star S)) (Horizon.cross_smooth (D.smooth_star S) contDiff_snd)
    (D.electric_flux S h) η s hs ht

theorem closed_magnetic (h : D.Equations S) (η : Angle) (s : ℝ) (hs : 0 < s)
    (ht : s < (O.physical S).T (sky η)) :
    HasDerivAt (fun t => density (O.physical S) (field O S D).b t (sky η))
      (divZS (current (field O S D).t) s η) s := by
  rw [div_eq O S (field O S D).ht D.ht (fun _ _ => rfl) η ht]
  exact closed O S (F := current D.t) (Horizon.cross_smooth D.ht contDiff_snd) (D.magnetic_flux S h) η s hs ht

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
