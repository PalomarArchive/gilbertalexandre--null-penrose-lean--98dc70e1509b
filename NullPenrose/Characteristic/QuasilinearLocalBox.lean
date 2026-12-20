module

public import NullPenrose.Characteristic.QuasilinearLocalData

/-!
# Geometry of a local angular rectangle

The characteristic faces are mapped from the two longitudinal sides.
Projection to the long face keeps the time and angular coordinates fixed.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

def ang : Point →L[ℝ] Plane :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj i.succ).comp (ContinuousLinearMap.snd ℝ ℝ Space)

@[simp] theorem ang_apply (p : Point) (i : Fin 2) : ang p i = p.2 i.succ := rfl

def U (p : Point) : ℝ := (p.1 - p.2 0) / 2
def Vcoord (p : Point) : ℝ := (p.1 + p.2 0) / 2

theorem decode_one (p : Point) : decode 1 p = (U p,Vcoord p,ang p) := by
  ext <;> simp [decode_apply,U,Vcoord]

def region (ε V : ℝ) (x : Plane) (r : ℝ) : Set Point :=
  (decode 1) ⁻¹' Transverse.slab ε V (closedBall x r)

theorem mem_region : p ∈ region ε V x r ↔
    U p ∈ Icc 0 ε ∧ Vcoord p ∈ Icc 0 V ∧ ang p ∈ closedBall x r := by
  rw [region,mem_preimage,decode_one]
  rfl

theorem compact (ε V : ℝ) (x : Plane) (r : ℝ) : IsCompact (region ε V x r) := by
  have he : region ε V x r = encode 1 '' Transverse.slab ε V (closedBall x r) := by
    ext q
    refine ⟨fun h => ⟨decode 1 q,h,encode_decode zero_lt_one q⟩,?_⟩
    rintro ⟨p,hp,rfl⟩
    simpa only [region,mem_preimage,decode_encode zero_lt_one] using hp
  rw [he]
  exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image
    (encode 1).continuous

def lo (x : Plane) (r : ℝ) : Space := Fin.cons (-1) (fun i => x i - r)

def hi (x : Plane) (r : ℝ) : Space := Fin.cons 1 (fun i => x i + r)

@[simp] theorem lo_zero (x : Plane) (r : ℝ) : lo x r 0 = -1 := Fin.cons_zero _ _
@[simp] theorem hi_zero (x : Plane) (r : ℝ) : hi x r 0 = 1 := Fin.cons_zero _ _

@[simp] theorem lo_succ (x : Plane) (r : ℝ) (i : Fin 2) : lo x r i.succ = x i - r :=
  Fin.cons_succ _ _ _

@[simp] theorem hi_succ (x : Plane) (r : ℝ) (i : Fin 2) : hi x r i.succ = x i + r :=
  Fin.cons_succ _ _ _

def box (b : ℝ) (x : Plane) (r : ℝ) := Icc ((0:ℝ),lo x r) (b,hi x r)

theorem box_time (h : p ∈ box b x r) : p.1 ∈ Icc 0 b := ⟨h.1.1,h.2.1⟩

theorem box_z (h : p ∈ box b x r) : p.2 0 ∈ Icc (-1 : ℝ) 1 :=
  ⟨by simpa using h.1.2 0,by simpa using h.2.2 0⟩

theorem box_ang (h : p ∈ box b x r) (hr : 0 < r) : ang p ∈ closedBall x r := by
  rw [mem_closedBall,dist_pi_le_iff hr.le]
  intro i
  have h₁ : x i - r ≤ ang p i := by simpa using h.1.2 i.succ
  have h₂ : ang p i ≤ x i + r := by simpa using h.2.2 i.succ
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith,by linarith⟩

theorem ang_cone (p : Point) : ang (cone 1 p) = ang p := by
  ext i
  simp [cone_apply]

def sector (V : ℝ) (x : Plane) (r : ℝ) : Set Point :=
  {p | p.1 ∈ Icc 0 V ∧ 0 ≤ U p ∧ 0 ≤ Vcoord p ∧ ang p ∈ closedBall x r}

theorem in_sector (h : p ∈ box b x r) (hr : 0 < r) (hb : b ≤ V) :
    cone 1 p ∈ sector V x r := by
  have ht := box_time h
  have hz := box_z h
  unfold sector U Vcoord
  simp only [mem_ofPred_eq,cone_time_value,cone_z_value,div_one,ang_cone]
  refine ⟨⟨ht.1,ht.2.trans hb⟩,?_,?_,box_ang h hr⟩
  · linarith [mul_le_mul_of_nonneg_left hz.2 ht.1]
  · linarith [mul_le_mul_of_nonneg_left hz.1 ht.1]

theorem sector_region (h : p ∈ sector V x r) (hε : U p ≤ ε) : p ∈ region ε V x r := by
  refine mem_region.mpr ⟨⟨h.2.1,hε⟩,⟨h.2.2.1,?_⟩,h.2.2.2⟩
  have hu := h.2.1
  unfold U at hu
  unfold Vcoord
  linarith [h.1.2]

def project (p : Point) : Point := (p.1,Function.update p.2 0 p.1)

theorem projection (h : p ∈ sector V x r) (hε : 0 < ε) :
    project p ∈ region ε V x r ∧ U (project p) = 0 ∧ dist p (project p) ≤ 2 * U p := by
  have hu : U (project p) = 0 := by simp [U,project]
  have hv : Vcoord (project p) = p.1 := by simp [Vcoord,project]
  have hang : ang (project p) = ang p := by ext i; simp [project]
  refine ⟨mem_region.mpr ⟨by rw [hu]; exact ⟨le_rfl,hε.le⟩,
    by rw [hv]; exact h.1,by rw [hang];exact h.2.2.2⟩,hu,?_⟩
  have hn := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.2.1
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨by simpa [project] using hn,(dist_pi_le_iff hn).mpr (fun i => ?_)⟩
  rcases eq_or_ne i 0 with rfl | hi
  · have hu' := h.2.1
    simp only [project,Function.update_self,Real.dist_eq,U,abs_le]
    unfold U at hu'
    constructor <;> linarith
  simpa [project,hi] using hn

theorem regular (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r) :
    ContDiffAt ℝ 1 B p ∧ ContDiffAt ℝ 1 C p := by
  simpa only [encode_decode zero_lt_one] using h.regular (decode 1 p) hp

theorem smooth (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r) :
    ContDiffAt ℝ ∞ w p := by
  simpa only [encode_decode zero_lt_one] using h.smooth (decode 1 p) hp

theorem spatial (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r) :
    Symmetric (C p) ∧ Positive (C p) := by
  simpa only [encode_decode zero_lt_one] using h.spatial (decode 1 p) hp

theorem zero (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r)
    (hz : U p = 0 ∨ Vcoord p = 0) : w p = 0 := by
  simpa only [encode_decode zero_lt_one] using
    h.data (decode 1 p) hp (by simpa only [decode_one] using hz)

theorem null_u (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r)
    (hz : U p = 0) :
    NullCovector (B p) (C p) (-1) ∧ ∀ i : Fin 2, B p i.succ = 2 * C p 0 i.succ := by
  simpa only [encode_decode zero_lt_one] using
    h.left (decode 1 p) hp (by simpa only [decode_one] using hz)

theorem null_v (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r)
    (hz : Vcoord p = 0) : NullCovector (B p) (C p) 1 := by
  simpa only [encode_decode zero_lt_one] using
    h.right (decode 1 p) hp (by simpa only [decode_one] using hz)

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
