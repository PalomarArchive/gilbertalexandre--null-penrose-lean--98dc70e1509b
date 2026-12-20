module

public import NullPenrose.Characteristic.SpinDominant
public import NullPenrose.ShearedComplete.FiniteSheet

/-!
# The characteristic data induced by the spacetime metric

The source functions are the curvature contractions on the closed
sheet. Only causal positivity of the outgoing stress row and the sign
of the transverse expansion on the initial cut are imposed.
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

namespace Data

variable (D : Data)

lemma j_focusing (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2))) :
    D.polar.j (s,nVec ω.1 ω.2) = focusing (skyBlock D.Q ω s)
      (skyBlock (radial (radial D.Q)) ω s) :=
  (D.polar.j_eq ω hs).trans ((D.pencil ω).density hs)

lemma J_entry (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2)))
    (i : Fin 2) :
    D.J ν (s,nVec ω.1 ω.2) ⬝ᵥ axes ω i =
      NullConstraints.evF (skyBlock D.Q ω s)
        (project (axes ω) ((D.incoming ν).mixedRicci (s,nVec ω.1 ω.2))) i := by
  have hx : (s,nVec ω.1 ω.2).2 ∈ S2 := nVec_dot_self _ _
  rw [J, dual_dot, (axes_frame ω).dot_eq, (D.invE_plane hx).tangent, zero_mul, add_zero]
  have he (j : Fin 2) :
      D.invE (s,nVec ω.1 ω.2) (axes ω i) ⬝ᵥ axes ω j =
      NullConstraints.tinv (skyBlock D.Q ω s) j i := by
    have hg : E (D.polar.X ω) s = skyBlock D.Q ω s := (D.pencil ω).ray_M hs.2
    rw [← hg, ← Parallel.inverse_entry, ← D.polar.block_inv ω hs]
    rfl
  rw [he, he, NullConstraints.evF, project, project]
  ring

lemma J_square (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2))) :
    let y := (s,nVec ω.1 ω.2)
    let A := skyBlock D.Q ω s
    let J := project (axes ω) ((D.incoming ν).mixedRicci y)
    D.J ν y ⬝ᵥ D.J ν y = NullConstraints.evF A J 0 ^ 2 + NullConstraints.evF A J 1 ^ 2 := by
  have hx : (s,nVec ω.1 ω.2).2 ∈ S2 := nVec_dot_self _ _
  dsimp only
  rw [(axes_frame ω).dot_eq, D.J_tan ν hx, D.J_entry ν ω hs, D.J_entry ν ω hs]
  ring

variable {D}

lemma Dominant.incoming {ν : ℝ} (hd : D.Dominant ν) : (D.incoming ν).Dominant := by
  intro ω s hs
  have h := hd.cone (s,nVec ω.1 ω.2) ⟨nVec_dot_self _ _,hs⟩
  rw [D.J_square ν ω hs, D.j_focusing ω hs] at h
  exact h.2

lemma dominant_iff (D : Data) (ν : ℝ) : D.Dominant ν ↔ (D.incoming ν).Dominant := by
  refine ⟨Dominant.incoming, fun h => Cone.dominant ?_⟩
  rintro ⟨s,x⟩ hz
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  have hh := h (θ,φ) s hz.2
  erw [D.J_square ν (θ,φ) hz.2, D.j_focusing (θ,φ) hz.2]
  exact ⟨D.nonneg (θ,φ) _ hz.2,hh⟩

structure Admissible (D : Data) (ν : ℝ) : Prop where
  dominant : D.Dominant ν
  expansion : ∀ x ∈ S2, 0 ≤ D.p (0,x)

variable {ν : ℝ}

def Admissible.sheet (h : D.Admissible ν) : FiniteSheet where
  toIncoming := D.incoming ν
  dec := h.dominant.incoming
  hp := h.expansion

def Admissible.physical (h : D.Admissible ν) : Physical := h.sheet.physical

namespace Admissible

variable (h : D.Admissible ν)

lemma rad_sq (s θ φ : ℝ) :
    h.physical.fitted.rad s θ φ ^ 2 = D.volume (s,nVec θ φ) :=
  h.physical.fitted.r_sq _

lemma cross (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec θ φ))) :
    HasDerivAt (fun t => D.volume (t,nVec θ φ) * D.p (t,nVec θ φ))
      (h.physical.fitted.cross ν s θ φ) s := by
  let K := h.physical.fitted
  have hm : K.innerMatter s θ φ = D.energy ν (s,nVec θ φ) :=
    (K.innerMatter_eq _ _ hs).trans (ite_eq_left hs.2)
  have hd := radial_deriv ((D.volume_C2.differentiable (by norm_num)) (s,nVec θ φ))
  have hp := radial_deriv ((D.p_C2.differentiable (by norm_num)) (s,nVec θ φ))
  refine (hd.mul hp).congr_deriv ?_
  rw [D.radial_volume (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,hs⟩, FittedMomentumCone.cross,
    h.rad_sq, hm, GraphCoframe.gauss, GraphCoframe.divergence, GraphCoframe.square,
    ← skyDiv_polar, ← skyDiv_polar]
  let z := (s,nVec θ φ)
  change D.theta z * D.volume z * D.p z + D.volume z * radial D.p z =
    D.volume z * (-(D.intrinsic z) + skyDiv D.flux z / D.volume z +
      D.flux z ⬝ᵥ D.W z / D.volume z + D.energy ν z - 3 * ν)
  rw [energy]
  ring

theorem levelP (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec θ φ))) :
    h.physical.fitted.levelP ν s θ φ = D.p (s,nVec θ φ) := by
  let K := h.physical.fitted
  let f := fun t => D.volume (t,nVec θ φ) * D.p (t,nVec θ φ)
  let g := fun t => K.cross ν t θ φ
  have hf : Continuous f := (D.volume_C2.continuous.mul D.p_C2.continuous).comp
    (continuous_id.prodMk continuous_const)
  have hg : Continuous g :=
    Continuous.comp (g := fun z : ℝ × ℝ × ℝ => K.cross ν z.1 z.2.1 z.2.2)
      (f := fun t => (t,θ,φ)) (FittedMomentumCone.cross_cont (K := K) h.physical.fitted_smooth ν)
      (continuous_id.prodMk continuous_const)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt f (g t) t :=
    h.cross θ φ ⟨ht.1.le,ht.2.le.trans hs.2⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf.continuousOn
    hd (hg.intervalIntegrable 0 s)
  change (h.physical.fitted.rad 0 θ φ ^ 2 * D.p (0,nVec θ φ) + ∫ t in (0:ℝ)..s, g t) /
      h.physical.fitted.rad s θ φ ^ 2 = _
  rw [h.rad_sq, h.rad_sq, he]
  change (f 0 + (f s - f 0)) / D.volume _ = _
  rw [add_sub_cancel]
  exact mul_div_cancel_left₀ _ (D.volume_pos _).ne'

end Admissible

end Data

end Horizon

end

end NullPenrose.ShearedFit
