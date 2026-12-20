module

public import NullPenrose.Characteristic.QuasilinearUpperBlend

/-!
# Angular normalization of the coordinate extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat Event)

variable {p : Slice} {q : Spacetime} {z : Parameters} {x : Plane} {E : Event}
  {i j : Bool} {L R : LegJet Spacetime}

def square (E : Event) : ℝ := E.2.2 ⬝ᵥ E.2.2

theorem square_smooth : ContDiff ℝ ∞ square := by
  unfold square dotProduct
  fun_prop

/-- Project the ambient angular component to the unit sphere. -/
def project (E : Event) : Event :=
  (E.1,E.2.1,(Real.sqrt (square E))⁻¹ • E.2.2)

theorem project_unit (h : 0 < square E) : project E ∈ RadialChart.sphere := by
  change ((Real.sqrt (square E))⁻¹ • E.2.2) ⬝ᵥ ((Real.sqrt (square E))⁻¹ • E.2.2) = 1
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem project_smooth (h : 0 < square E) : ContDiffAt ℝ ∞ project E :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (((square_smooth.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos_of_pos h).ne').smul
      contDiffAt_snd.snd))

def embed (i : Bool) := RadialChart.chart (pole i)
def recover (i : Bool) := RadialChart.coords (pole i) ∘ project

theorem embed_smooth (i : Bool) : ContDiff ℝ ∞ (embed i) :=
  RadialChart.chart_smooth _

theorem embed_unit (i : Bool) (q : Spacetime) : square (embed i q) = 1 :=
  RadialChart.stereo_unit (pole_sq i) (q 2) (q 3)

theorem project_embed (i : Bool) (q : Spacetime) : project (embed i q) = embed i q := by
  rw [project,embed_unit,Real.sqrt_one,inv_one,one_smul]

theorem recover_smooth (i : Bool) (q : Spacetime) :
    ContDiffAt ℝ ∞ (recover i) (embed i q) := by
  have h : project (embed i q) ∈ RadialChart.patch (pole i) := by
    rw [project_embed]
    exact RadialChart.chart_patch (pole_sq i) q
  exact ((RadialChart.coords_smooth _).contDiffAt
    ((RadialChart.patch_open _).mem_nhds h)).comp _ (project_smooth (by rw [embed_unit]; simp))

theorem recover_embed (i : Bool) (q : Spacetime) : recover i (embed i q) = q := by
  rw [recover,Function.comp_apply,project_embed]
  exact RadialChart.coords_chart (pole_sq i) q

theorem recover_velocity (i : Bool) (q w : Spacetime) :
    fderiv ℝ (recover i) (embed i q) (fderiv ℝ (embed i) q w) = w := by
  have he : recover i ∘ embed i = id := funext (recover_embed i)
  have hh := fderiv_comp q ((recover_smooth i q).differentiableAt (by simp))
    ((embed_smooth i).differentiable (by simp) _)
  rw [he,fderiv_id] at hh
  exact DFunLike.congr_fun hh.symm w

def usable (i : Bool) : Set Event :=
  {E | 0 < square E ∧ project E ∈ RadialChart.patch (pole i)}

theorem embed_usable (i : Bool) (q : Spacetime) : embed i q ∈ usable i := by
  refine ⟨by rw [embed_unit]; exact one_pos,?_⟩
  rw [project_embed]
  exact RadialChart.chart_patch (pole_sq i) q

theorem usable_open (i : Bool) : IsOpen (usable i) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  filter_upwards [square_smooth.continuous.continuousAt.eventually (lt_mem_nhds hy.1),
    (project_smooth hy.1).continuousAt.eventually ((RadialChart.patch_open _).eventually_mem hy.2)]
    with z hz hz'
  exact ⟨hz,hz'⟩

theorem recover_change (j : Bool) (h : E ∈ usable i) :
    Φ i j (recover i E) = recover j E := by
  rw [Stereo.transition,recover,Function.comp_apply,
    RadialChart.chart_coords (pole_sq i) (project_unit h.1) h.2]
  rfl

def ambient (i : Bool) (L R : LegJet Spacetime) :=
  (L.map (embed i)).blend (R.map (embed i))

def coordinate (i : Bool) (L R : LegJet Spacetime) : Slice → Spacetime :=
  recover i ∘ ambient i L R

theorem ambient_smooth (i : Bool)
    (hl : L.Smooth p.2) (hr : R.Smooth (p.1,p.2.2))
    (hl' : L.Smooth (0,p.2.2)) (hr' : R.Smooth (0,p.2.2)) :
    ContDiffAt ℝ ∞ (ambient i L R) p :=
  LegJet.blend_smooth (hl.map (embed_smooth i).contDiffAt) (hr.map (embed_smooth i).contDiffAt)
    (hl'.map (embed_smooth i).contDiffAt) (hr'.map (embed_smooth i).contDiffAt)

structure Compatible (L R : LegJet Spacetime) (x : Plane) : Prop where
  left : L.Smooth (0,x)
  right : R.Smooth (0,x)
  compatibility : L.Matches R x

namespace Compatible

variable (h : Compatible L R x)
include h

theorem lift (i : Bool) :
    (L.map (embed i)).Matches (R.map (embed i)) x :=
  h.compatibility.map h.left h.right (embed_smooth i).contDiffAt

theorem ambient_long (i : Bool) (v : ℝ) :
    ambient i L R (0,v,x) = embed i (L.point (v,x)) := (h.lift i).long v

theorem ambient_short (i : Bool) (u : ℝ) :
    ambient i L R (u,0,x) = embed i (R.point (u,x)) := (h.lift i).short u

theorem long (i : Bool) (v : ℝ) : coordinate i L R (0,v,x) = L.point (v,x) := by
  rw [coordinate,Function.comp_apply,h.ambient_long,recover_embed]

theorem short (i : Bool) (u : ℝ) : coordinate i L R (u,0,x) = R.point (u,x) := by
  rw [coordinate,Function.comp_apply,h.ambient_short,recover_embed]

theorem long_smooth (i : Bool) {v : ℝ} (hv : L.Smooth (v,x)) :
    ContDiffAt ℝ ∞ (coordinate i L R) (0,v,x) := by
  unfold coordinate
  apply ContDiffAt.comp _ _ (ambient_smooth i hv h.right h.left h.right)
  rw [h.ambient_long]
  exact recover_smooth _ _

theorem short_smooth (i : Bool) {u : ℝ} (hu : R.Smooth (u,x)) :
    ContDiffAt ℝ ∞ (coordinate i L R) (u,0,x) := by
  unfold coordinate
  apply ContDiffAt.comp _ _ (ambient_smooth i h.left hu h.left h.right)
  rw [h.ambient_short]
  exact recover_smooth _ _


theorem long_normal (i : Bool) {v : ℝ} (hv : L.Smooth (v,x)) :
    fderiv ℝ (coordinate i L R) (0,v,x) (eU Plane) = L.normal (v,x) := by
  have hc : HasDerivAt (fun u => ambient i L R (u,v,x))
      (fderiv ℝ (embed i) (L.point (v,x)) (L.normal (v,x))) 0 :=
    (h.lift i).long_curve (h.right.map (embed_smooth i).contDiffAt) v
  have hh : ContDiffAt ℝ ∞ (recover i) (ambient i L R (0,v,x)) := by
    rw [h.ambient_long]
    exact recover_smooth _ _
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  rw [h.ambient_long,recover_velocity] at hd
  have he : HasDerivAt (fun u => (u,v,x)) (eU Plane) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (((h.long_smooth i hv).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 he).unique hd

theorem short_normal (i : Bool) {u : ℝ} (hu : R.Smooth (u,x)) :
    fderiv ℝ (coordinate i L R) (u,0,x) (eV Plane) = R.normal (u,x) := by
  have hc : HasDerivAt (fun v => ambient i L R (u,v,x))
      (fderiv ℝ (embed i) (R.point (u,x)) (R.normal (u,x))) 0 :=
    (h.lift i).short_curve (h.left.map (embed_smooth i).contDiffAt) u
  have hh : ContDiffAt ℝ ∞ (recover i) (ambient i L R (u,0,x)) := by
    rw [h.ambient_short]
    exact recover_smooth _ _
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  rw [h.ambient_short,recover_velocity] at hd
  have he : HasDerivAt (fun v => (u,v,x)) (eV Plane) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact (((h.short_smooth i hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 he).unique hd

end Compatible

end NullPenrose.Characteristic.Goursat.Crossing.Upper
