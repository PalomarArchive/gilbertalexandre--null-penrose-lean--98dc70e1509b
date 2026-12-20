module

public import NullPenrose.Characteristic.PrescribedCurrent

/-!
# The Einstein tensor realizes prescribed fluxes

Cross-focusing identifies the spacetime energy density in the open
segment. The equality extends to both boundary cuts by continuity.
The three components of the stress vector then give the spacetime
energy condition.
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

namespace Prescription

variable {C : Chart} {ν : ℝ} (R : Prescription C ν)

include R in
lemma convergence : C.S.NullConvergence := C.S.convergence R.dominant

local notation "D" => C.data R.convergence

lemma energy_interior (s θ φ : ℝ) (hs : s ∈ Ioo 0 (C.S.T (nVec θ φ))) :
    (D).energy ν (s,nVec θ φ) = R.e (s,nVec θ φ) := by
  have h := C.S.collar_cross R.convergence C.M.torsion (C.P R.convergence)
    C.torsion_C2 (C.P_C2 R.convergence) ν s θ φ hs
  have h₀ := R.cross s θ φ hs
  have hr := h.unique (h₀.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hs)
    (fun _ ht => congrArg (fun q => C.S.rawVolume _ * q)
      (R.matchP (x := (_,nVec θ φ)) ⟨nVec_dot_self _ _,Ioo_subset_Icc_self ht⟩))))
  have hz : (s,nVec θ φ) ∈ tube C.S.T := ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
  have hv := C.S.rawVolume_pos (θ,φ) (Ioo_subset_Icc_self hs)
  dsimp only [ScreenMetric.rawCross] at hr
  rw [R.divergence _ _ _ hz.2,R.square hz] at hr
  exact add_left_cancel (sub_left_inj.mp (mul_left_cancel₀ hv.ne' hr))

lemma energy : EqOn ((D).energy ν) R.e (tube C.S.T) := by
  rintro ⟨s,x⟩ hz
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  exact close_eq (C.S.hT _ hz.1)
    (((D).energy_cont ν).comp (continuous_id.prodMk continuous_const)).continuousOn
    (R.density.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => R.energy_interior t θ φ ht) hz.2

include R in
theorem admissible : C.Admissible ν := by
  apply (C.admissible_iff R.convergence ν).mpr
  constructor
  · apply (C.S.collar_dominant R.convergence C.M.torsion (C.P R.convergence)
      C.torsion_C2 (C.P_C2 R.convergence) ν).mpr
    intro ω s hs
    have hz : (s,nVec ω.1 ω.2) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
    dsimp only
    change 0 ≤ _ ∧ 0 ≤ (D).energy ν _ ∧ _ ≤ _ * (D).energy ν _
    rw [R.energy hz,R.mixed ω hs]
    exact R.dominant ω s hs
  · intro x hx
    have hz : (0,x) ∈ tube C.S.T := ⟨hx,le_rfl,(C.S.hT _ hx).le⟩
    rw [R.matchP hz]
    exact R.initial x hx

end Prescription

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
