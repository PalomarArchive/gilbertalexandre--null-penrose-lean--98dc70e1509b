module

public import NullPenrose.Restart.LongLegJet

/-!
# Scalar transport equations along the round generators
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

lemma scale_along (p : Coord) (k : Index) (hk : k = 2 ∨ k = 3) :
    HasDerivAt (fun t => σ (update p k t 2) (update p k t 3))
      (-(p k) * σ (p 2) (p 3)^2) (p k) := by
  rcases hk with rfl|rfl
  · simpa using scale_x (p 2) (p 3)
  simpa using scale_z (p 2) (p 3)

namespace Data

variable (D : Data) (i : Bool) {p : Coord}

theorem radial_height (hp : p 1 = 0) (hv : p 0 ∈ D.interval) :
    pd 0 (D.height i) p = 2 * D.r (p 0) * σ (p 2) (p 3)^2 := by
  rw [tangent (g := fun z => D.r (z 0)^2 * σ (z 2) (z 3)^2)
    (by decide) hp (fun z hz => D.height_eq i hz)]
  simp [pd,((D.r_deriv hv).fun_pow 2).deriv]

theorem normal_height (p : Coord) :
    pd 1 (D.height i) p = D.transverse i p * σ (p 2) (p 3)^2 := by
  have hs : (fun t => D.height i (update p 1 t)) =
      fun t => (D.r (p 0)^2 + t * D.transverse i p) * σ (p 2) (p 3)^2 := by
    funext t
    have ha (F : Angular) : F i (update p 1 t) = F i p :=
      F.fixed _ _ _ (by simp) (by simp)
    simp [height,transverse,ha]
  rw [pd,hs]
  simp

theorem angles_height (hp : p 1 = 0) (k : Index) (hk : k = 2 ∨ k = 3) :
    pd k (D.height i) p = -2 * D.r (p 0)^2 * p k * σ (p 2) (p 3)^3 := by
  have h₀ : (0 : Index) ≠ k := by rcases hk with rfl|rfl <;> decide
  have h₁ : k ≠ 1 := by rcases hk with rfl|rfl <;> decide
  rw [tangent (g := fun z => D.r (z 0)^2 * σ (z 2) (z 3)^2) h₁ hp
    (fun z hz => D.height_eq i hz)]
  unfold pd
  simp only [update_of_ne h₀]
  rw [(((scale_along p k hk).fun_pow 2).const_mul (D.r (p 0)^2)).deriv]
  simp only [update_eq_self]
  ring

theorem radial_second (hp : p 1 = 0) (hv : p 0 ∈ D.interval) :
    pd 0 (pd 0 (D.height i)) p = 2 * σ (p 2) (p 3)^2 := by
  have hf : (fun t => pd 0 (D.height i) (update p 0 t)) =ᶠ[𝓝 (p 0)]
      fun t => 2 * D.r t * σ (p 2) (p 3)^2 := by
    filter_upwards [isOpen_Ioi.eventually_mem hv] with t ht
    rw [D.radial_height i (by simp [hp]) (by simpa [interval] using ht)]
    simp
  rw [pd,hf.deriv_eq]
  simp [(D.r_deriv hv).deriv]

theorem radial_angles (hp : p 1 = 0) (hv : p 0 ∈ D.interval) (k : Index)
    (hk : k = 2 ∨ k = 3) :
    pd 0 (pd k (D.height i)) p =
      -4 * D.r (p 0) * p k * σ (p 2) (p 3)^3 := by
  have h₀ : k ≠ 0 := by rcases hk with rfl|rfl <;> decide
  rw [tangent (g := fun z => -2 * D.r (z 0)^2 * z k * σ (z 2) (z 3)^3) (by decide) hp
    (fun z hz => D.angles_height i hz k hk)]
  simp only [pd,update_self,update_of_ne h₀,show (2:Index) ≠ 0 by decide,
    show (3:Index) ≠ 0 by decide,ne_eq,not_false_eq_true,update_of_ne]
  rw [(((((D.r_deriv hv).fun_pow 2).const_mul (-2)).mul_const (p k)).mul_const
    (σ (p 2) (p 3)^3)).deriv]
  ring

theorem angles_second (hp : p 1 = 0) (k : Index) (hk : k = 2 ∨ k = 3) :
    pd k (pd k (D.height i)) p =
      -2 * D.r (p 0)^2 * σ (p 2) (p 3)^3 +
        6 * D.r (p 0)^2 * p k ^ 2 * σ (p 2) (p 3)^4 := by
  have h₀ : (0 : Index) ≠ k := by rcases hk with rfl|rfl <;> decide
  have h₁ : k ≠ 1 := by rcases hk with rfl|rfl <;> decide
  rw [tangent (g := fun z => -2 * D.r (z 0)^2 * z k * σ (z 2) (z 3)^3) h₁ hp
    (fun z hz => D.angles_height i hz k hk)]
  unfold pd
  simp only [update_of_ne h₀,update_self]
  rw [(((hasDerivAt_id' (p k)).const_mul (-2 * D.r (p 0)^2)).fun_mul
    ((scale_along p k hk).fun_pow 3)).deriv]
  simp only [update_eq_self]
  ring

theorem radial_transverse (hv : p 0 ∈ D.interval) :
    pd 0 (D.transverse i) p = -1 + (D.G i p)^2 / D.r (p 0)^2 - 3 * D.ν * D.r (p 0)^2 := by
  have hr := D.r_deriv hv
  have hp := D.r_pos (p 0)
  have h := ((hr.neg.add_const (D.M i p)).fun_sub
    ((hasDerivAt_const (p 0) ((D.G i p)^2)).fun_div hr hp.ne')).fun_sub
      ((hr.fun_pow 3).const_mul D.ν)
  simp only [Pi.neg_apply] at h
  simp only [pd,transverse,update_self,Angular.radial]
  rw [h.deriv]
  ring

theorem cross (hv : p 0 ∈ D.interval) :
    pd 0 (pd 1 (D.height i)) p =
      (-1 + (D.G i p)^2 / D.r (p 0)^2 - 3 * D.ν * D.r (p 0)^2) * σ (p 2) (p 3)^2 := by
  rw [show pd 1 (D.height i) = fun z => D.transverse i z * σ (z 2) (z 3)^2 from
    funext (D.normal_height i)]
  have hd := pd_spec (D.transverse_smooth i) p 0
  rw [D.radial_transverse i hv] at hd
  simp only [pd]
  simp only [ne_eq,show (2:Index) ≠ 0 by decide,show (3:Index) ≠ 0 by decide,
    not_false_eq_true,update_of_ne]
  exact (hd.mul_const _).deriv

theorem gauss (hv : p 0 ∈ D.interval) :
    pd 0 (D.P i) p = -2 * D.G i p / D.r (p 0)^3 := by
  have hp := D.r_pos (p 0)
  have h := (hasDerivAt_const (p 0) (D.G i p)).fun_div
    ((D.r_deriv hv).fun_pow 2) (pow_ne_zero 2 hp.ne')
  simp only [pd,P,update_self,Angular.radial]
  rw [h.deriv]
  field_simp
  ring

theorem sphere_curvature (hp : p 1 = 0) :
    (((D.screenJet i p).H 2 2 + (D.screenJet i p).H 3 3) / (D.screenJet i p).s -
      ((D.screenJet i p).d 2 ^ 2 + (D.screenJet i p).d 3 ^ 2) / (D.screenJet i p).s ^ 2) / 2 =
      -(σ (p 2) (p 3)^2) := by
  have hr := D.r_pos (p 0)
  have hs := scale_pos (p 2) (p 3)
  simp only [screenJet,Matrix.of_apply,D.height_eq i hp,D.angles_height i hp 2 (.inl rfl),
    D.angles_height i hp 3 (.inr rfl),D.angles_second i hp 2 (.inl rfl),
    D.angles_second i hp 3 (.inr rfl)]
  field_simp
  linear_combination 2 * scale_identity (p 2) (p 3)


theorem laws (hp : p 1 = 0) (hv : p 0 ∈ D.interval) :
    (D.screenJet i p).Laws D.ν (D.P i p) (pd 0 (D.P i) p) := by
  have hr := D.r_pos (p 0)
  have hs := scale_pos (p 2) (p 3)
  constructor
  · simp only [screenJet,Matrix.of_apply,D.height_eq i hp,D.radial_height i hp hv,
      D.radial_second i hp hv]
    field_simp
  · simp only [screenJet,Matrix.of_apply,D.height_eq i hp,D.radial_height i hp hv,
      D.radial_angles i hp hv 2 (.inl rfl), D.angles_height i hp 2 (.inl rfl)]
    field_simp
    ring
  · simp only [screenJet,Matrix.of_apply,D.height_eq i hp,D.radial_height i hp hv,
      D.radial_angles i hp hv 3 (.inr rfl), D.angles_height i hp 3 (.inr rfl)]
    field_simp
    ring
  · rw [D.sphere_curvature i hp]
    simp only [screenJet,Matrix.of_apply,D.height_eq i hp,D.cross i hv,P]
    field_simp
  · rw [D.gauss i hv]
    simp only [screenJet,D.height_eq i hp,D.radial_height i hp hv,P]
    field_simp
    ring

theorem constraints (hp : p 1 = 0) (hv : p 0 ∈ D.interval) :
    Constraints 1 0 (D.metric i) (D.potential i) D.ν p :=
  D.constraints_of_laws i hp (D.laws i hp hv)


theorem theta (hp : p 1 = 0) (hv : p 0 ∈ D.interval) :
    GaugeData.Leg.expansion 1 0 (D.metric i p) (pdM (D.metric i) p) 0 =
      2 / D.r (p 0) := by
  have hr := D.r_pos (p 0)
  have hs := scale_pos (p 2) (p 3)
  rw [D.expansion_eq i hp,D.radial_height i hp hv,D.height_eq i hp]
  field_simp

theorem expansion (hp : p 1 = 0) :
    GaugeData.Leg.expansion 1 0 (D.metric i p) (pdM (D.metric i) p) 1 =
      D.trace i p := by
  have hr := D.r_pos (p 0)
  have hs := scale_pos (p 2) (p 3)
  rw [D.expansion_eq i hp,D.normal_height i,D.transverse_eq,D.height_eq i hp]
  field_simp

theorem transverse_metric (hp : p 1 = 0) :
    pdM (D.metric i) p 1 = Companion.block
      (D.trace i p * D.height i p) 0 0 := by
  rw [D.first,D.normal_height i,D.transverse_eq,D.height_eq i hp,mul_assoc]

theorem radial_metric (hp : p 1 = 0) (hv : p 0 ∈ D.interval) :
    pdM (D.metric i) p 0 = Companion.block
      ((2 / D.r (p 0)) * D.height i p) 0 0 := by
  have hr := D.r_pos (p 0)
  rw [D.first,D.radial_height i hp hv,D.height_eq i hp]
  congr 1
  field_simp

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
