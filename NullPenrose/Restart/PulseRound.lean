module

public import NullPenrose.Restart.PulseRealization

/-!
# Realization of the round equality branch in the same null gauge
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

open Component Stereo

namespace RoundExtension

open Layer

def radial (f : ℝ → ℝ) : Scalar := fun _ s => f s

theorem smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial f).uncurry :=
  hf.comp contDiff_snd

theorem height {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    dx (radial f) = 0 := by
  funext p s
  exact dx_const (smooth hf) p.1 s (f s) (fun _ => rfl) p.2

theorem speed {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    dy (radial f) = radial (deriv f) := by
  funext p s
  exact (dy_spec (smooth hf) p s).deriv.symm

theorem speed_zero : dy (radial (fun _ => 0)) = 0 := by
  rw [speed contDiff_const]
  funext p s
  exact deriv_const s 0

theorem div_zero : Pulse.divergence (radial (fun _ => 0)) = 0 := by
  funext p s
  exact divergence_zero (smooth contDiff_const) p.1 s (fun _ => rfl) p.2

variable (L : Parameters) (Q ν : ℝ)

def trace (s : ℝ) := -L.total Q ν s / L.size s

theorem trace_smooth : ContDiff ℝ ∞ (trace L Q ν) :=
  (L.trace_smooth Q ν).comp (contDiff_id.prodMk (contDiff_const (c := (0:V3))))

def data : Fields where
  r := radial L.positive
  w := radial (fun _ => 0)
  p := radial (trace L Q ν)
  E := radial (L.coulomb Q)
  t := radial (fun _ => 0)
  α := radial (fun _ => 0)
  ν := ν
  hr := smooth L.positive_smooth
  hw := contDiff_const
  hp := smooth (trace_smooth L Q ν)
  he := smooth (L.coulomb_smooth Q)
  ht := contDiff_const
  hα := contDiff_const
  positive _ := L.positive_pos

theorem area : (data L Q ν).area = radial L.size := rfl

theorem angular : (data L Q ν).angular = radial (fun _ => 0) := by
  funext z s
  rw [Fields.angular,area,height L.size_smooth]
  simp [radial]

theorem expansion : (data L Q ν).expansion =
    radial (fun s => deriv L.size s / (2 * L.size s)) := by
  funext z s
  rw [Fields.expansion,area,speed L.size_smooth]
  rfl

theorem coulomb (s : ℝ) :
    deriv (L.coulomb Q) s + 2 * (deriv L.size s / (2 * L.size s)) * L.coulomb Q s = 0 := by
  have hn := L.size_pos s
  have hd := (hasDerivAt_const s Q).fun_div
    (L.size_smooth.differentiable (by simp) s).hasDerivAt hn.ne'
  have he : L.coulomb Q = fun t => Q / L.size t := rfl
  rw [he,hd.deriv]
  field_simp
  ring

theorem focus (hL : L.b = L.a) {s : ℝ} (hs : 0 ≤ s) :
    deriv (deriv L.size) s - deriv L.size s * (deriv L.size s / (2 * L.size s)) = 0 := by
  have h : deriv (deriv L.positive) s = 0 := by
    rw [L.positive_second hs]
    simp [Parameters.acceleration,ConvexCutoff.rδ'',hL]
  have hp := L.positive_pos s
  rw [L.size_second,L.size_deriv,h,Parameters.size]
  field_simp
  ring


theorem cross (s : ℝ) :
    L.size s * deriv (trace L Q ν) s + deriv L.size s * trace L Q ν s =
      -1 + L.size s * L.coulomb Q s ^ 2 - 3*ν*L.size s := by
  have hd := (L.size_smooth.differentiable (by simp) s).hasDerivAt.fun_mul
    ((trace_smooth L Q ν).differentiable (by simp) s).hasDerivAt
  have he : (fun t => L.size t * trace L Q ν t) = fun t => -L.total Q ν t := by
    funext t
    exact mul_div_cancel₀ _ (L.size_pos t).ne'
  rw [he] at hd
  rw [add_comm,hd.unique (L.total_derivative Q ν s).fun_neg]
  have hp := L.positive_pos s
  rw [Parameters.source,Parameters.coulomb,Parameters.size]
  field_simp
  ring

theorem constraints (hL : L.b = L.a) (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (data L Q ν).Constraints (0,x) s := by
  have hd := (contDiff_infty_iff_deriv.mp L.size_smooth).2
  have hxp : ContDiff ℝ ∞ (fun t => deriv L.size t / (2*L.size t)) :=
    hd.div (contDiff_const.mul L.size_smooth) (fun t => (mul_pos zero_lt_two (L.size_pos t)).ne')
  constructor
  · exact congrFun (congrFun speed_zero _) _
  · rw [expansion,area]
    simp only [data,speed (L.coulomb_smooth Q),div_zero,Pi.zero_apply,zero_div]
    exact coulomb L Q s
  · rw [area,expansion,speed L.size_smooth,speed hd]
    simp only [data,radial,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
    exact focus L hL hs
  · rw [expansion,height hxp]
    simp [data,speed_zero,radial]
  · rw [angular,area,speed L.size_smooth]
    simp only [data,div_zero,speed (trace_smooth L Q ν),Pi.zero_apply,add_zero]
    simpa only [radial,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero]
      using! cross L Q ν s

theorem realize {T : ℝ} (ht : L.δ ≤ T) (hL : L.b = L.a) :
    Realizes (Round.datum L Q ν ht hL) (data L Q ν).collar := by
  refine Fields.realize _ _ ?_ speed_zero (fun x _ _ hs => constraints L Q ν hL x hs)
  constructor
  · rfl
  · intros; rfl
  · intros; simp [Round.datum,data,radial]
  · intros; rfl
  · intros; rfl
  · intros; simp [Round.datum,Parameters.field,data,radial]
  · intros; simp [Round.datum,data,radial]

end RoundExtension

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
