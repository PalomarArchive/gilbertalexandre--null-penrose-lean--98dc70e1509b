module

public import NullPenrose.Characteristic.QuasilinearCrossTrace
public import NullPenrose.Restart.CornerFace
public import NullPenrose.Restart.CornerStereoAxes

/-!
# Compatible coordinate jets at the upper null corner
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat Event)

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : Slice} {z : Parameters} {x : Plane}

structure LegJet (F : Type) where
  point : Parameters → F
  normal : Parameters → F

namespace LegJet

variable {L R : LegJet F}

def tangent (L : LegJet F) (z : Parameters) : F :=
  fderiv ℝ L.point z (1,0)

def mixed (L : LegJet F) (x : Plane) : F :=
  fderiv ℝ L.normal (0,x) (1,0)

structure Matches (L R : LegJet F) (x : Plane) : Prop where
  position : L.point (0,x) = R.point (0,x)
  first : L.tangent (0,x) = R.normal (0,x)
  second : R.tangent (0,x) = L.normal (0,x)
  derivative : L.mixed x = R.mixed x

structure Smooth (L : LegJet F) (z : Parameters) : Prop where
  point : ContDiffAt ℝ ∞ L.point z
  normal : ContDiffAt ℝ ∞ L.normal z

theorem Matches.flip (h : L.Matches R x) : R.Matches L x :=
  ⟨h.position.symm,h.second,h.first,h.derivative.symm⟩

def map (L : LegJet F) (φ : F → G) : LegJet G where
  point := φ ∘ L.point
  normal z := fderiv ℝ φ (L.point z) (L.normal z)

theorem Smooth.map {φ : F → G} (h : L.Smooth z) (hφ : ContDiffAt ℝ ∞ φ (L.point z)) :
    (L.map φ).Smooth z :=
  ⟨hφ.comp _ h.point,((hφ.fderiv_right (by simp)).comp _ h.point).clm_apply h.normal⟩

theorem Smooth.map_tangent {φ : F → G} (h : L.Smooth z) (hφ : ContDiffAt ℝ ∞ φ (L.point z)) :
    (L.map φ).tangent z = fderiv ℝ φ (L.point z) (L.tangent z) := by
  rw [tangent,LegJet.map,fderiv_comp _ (hφ.differentiableAt (by simp))
    (h.point.differentiableAt (by simp))]
  rfl

theorem Smooth.map_mixed {φ : F → G} (h : L.Smooth (0,x))
    (hφ : ContDiffAt ℝ ∞ φ (L.point (0,x))) :
    (L.map φ).mixed x =
      fderiv ℝ φ (L.point (0,x)) (L.mixed x) +
        fderiv ℝ (fderiv ℝ φ) (L.point (0,x)) (L.tangent (0,x)) (L.normal (0,x)) := by
  have h' := (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h'' := h.point.differentiableAt (by simp)
  change fderiv ℝ (fun z => (fderiv ℝ φ ∘ L.point) z (L.normal z)) (0,x) (1,0) = _
  rw [fderiv_clm_apply (h'.comp _ h'') (h.normal.differentiableAt (by simp)),
    fderiv_comp _ h' h'']
  rfl

theorem Matches.map {φ : F → G} (h : L.Matches R x)
    (hl : L.Smooth (0,x)) (hr : R.Smooth (0,x))
    (hφ : ContDiffAt ℝ ∞ φ (L.point (0,x))) : (L.map φ).Matches (R.map φ) x := by
  have hφ' : ContDiffAt ℝ ∞ φ (R.point (0,x)) := h.position ▸ hφ
  refine ⟨congrArg φ h.position,?_,?_,?_⟩
  · rw [hl.map_tangent hφ,h.position,h.first]
    rfl
  · rw [hr.map_tangent hφ',← h.position,h.second]
    rfl
  rw [hl.map_mixed hφ,hr.map_mixed hφ',h.position,h.derivative,h.first,h.second,
    (hφ'.isSymmSndFDerivAt (by simp)).eq (R.normal (0,x)) (L.normal (0,x))]

theorem Smooth.mixed (h : L.Smooth (0,x)) : ContDiffAt ℝ ∞ L.mixed x :=
  ((h.normal.fderiv_right (by simp)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

/-- A simultaneous first-order extension on both legs. The common mixed
derivative is counted only once. -/
def blend (L R : LegJet F) (p : Slice) : F :=
  let u := p.1
  let v := p.2.1
  let y := p.2.2
  (L.point (v,y) + R.point (u,y) - L.point (0,y)) +
    (u • (L.normal (v,y) - L.normal (0,y)) + v • (R.normal (u,y) - R.normal (0,y)) -
      (u * v) • L.mixed y)

theorem Matches.swap (h : L.Matches R x) (u v : ℝ) :
    blend L R (u,v,x) = blend R L (v,u,x) := by
  simp only [blend,h.position,h.derivative,mul_comm u v]
  abel

theorem blend_smooth (hl : L.Smooth p.2) (hr : R.Smooth (p.1,p.2.2))
    (hl' : L.Smooth (0,p.2.2)) (hr' : R.Smooth (0,p.2.2)) :
    ContDiffAt ℝ ∞ (blend L R) p := by
  have hx : ContDiffAt ℝ ∞ (fun z : Slice => z.2.2) p := by fun_prop
  have hm' : ContDiffAt ℝ ∞ L.mixed p.2.2 := Smooth.mixed hl'
  have hm := hm'.comp p hx
  have hy := contDiffAt_const (c := (0:ℝ)) |>.prodMk hx
  have hu : ContDiffAt ℝ ∞ (fun z : Slice => z.1) p := contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun z : Slice => z.2.1) p := by fun_prop
  exact (((hl.point.comp p contDiffAt_snd).add (hr.point.comp p (hu.prodMk hx))).sub
    (hl'.point.comp p hy)).add
      (((hu.smul ((hl.normal.comp p contDiffAt_snd).sub (hl'.normal.comp p hy))).add
        (hv.smul ((hr.normal.comp p (hu.prodMk hx)).sub (hr'.normal.comp p hy)))).sub
        ((hu.mul hv).smul hm))

theorem Matches.long (h : L.Matches R x) (v : ℝ) :
    blend L R (0,v,x) = L.point (v,x) := by simp [blend,h.position]

theorem Matches.short (h : L.Matches R x) (u : ℝ) :
    blend L R (u,0,x) = R.point (u,x) := by rw [h.swap,h.flip.long]


theorem along {A : Parameters → F} (h : ContDiffAt ℝ ∞ A z) :
    HasDerivAt (fun t => A (t,z.2)) (fderiv ℝ A z (1,0)) z.1 := by
  have hp : HasDerivAt (fun t => (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hp

theorem Matches.long_curve (h : L.Matches R x) (hr : R.Smooth (0,x)) (v : ℝ) :
    HasDerivAt (fun u => blend L R (u,v,x)) (L.normal (v,x)) 0 := by
  have h₁ := along hr.point
  have h₂ := along hr.normal
  change HasDerivAt (fun t => R.point (t,x)) (R.tangent (0,x)) 0 at h₁
  change HasDerivAt (fun t => R.normal (t,x)) (R.mixed x) 0 at h₂
  have hd := ((h₁.const_add (L.point (v,x))).sub_const (L.point (0,x))).add
    ((((hasDerivAt_id' (0:ℝ)).smul_const (L.normal (v,x) - L.normal (0,x))).add
      ((h₂.sub_const (R.normal (0,x))).const_smul v)).sub
      (((hasDerivAt_id' (0:ℝ)).mul_const v).smul_const (L.mixed x)))
  rw [h.second,← h.derivative,one_mul,one_smul] at hd
  convert hd using 1
  · rfl
  abel

theorem Matches.short_curve (h : L.Matches R x) (hl : L.Smooth (0,x)) (u : ℝ) :
    HasDerivAt (fun v => blend L R (u,v,x)) (R.normal (u,x)) 0 := by
  simp_rw [h.swap u]
  exact h.flip.long_curve hl u

end LegJet

end NullPenrose.Characteristic.Goursat.Crossing.Upper
