module

public import NullPenrose.Restart.CompanionFocusing

/-!
# The short-leg area equation and both corner expansions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

open NullPenrose.Characteristic

namespace Seed

variable (C : Seed)

def velocity (q : Coord) := C.p q / 2 - C.energy q * q 1

lemma velocity_smooth : ContDiff ℝ ∞ C.velocity :=
  (C.hp.div_const _).sub (C.energy_smooth.mul (show ContDiff ℝ ∞ (fun q : Coord => q 1) by fun_prop))

lemma pd_velocity (q : Coord) : pd 1 C.velocity q = -C.energy q := by
  have h : (fun x => C.velocity (update q 1 x)) = fun x => C.p q / 2 - C.energy q * x := by
    funext x
    have h₂ : update q 1 x 2 = q 2 := update_of_ne (by decide) _ _
    have h₃ : update q 1 x 3 = q 3 := update_of_ne (by decide) _ _
    rw [velocity,C.sp _ _ h₂ h₃,C.energy_static _ _ h₂ h₃,update_self]
  rw [pd,h]
  simp

lemma pd_scale {q : Coord} (h : 1/2 < C.raw q) : pd 1 C.scale q = C.velocity q := by
  have hr : (fun x => C.scale (update q 1 x)) =ᶠ[𝓝 (q 1)] C.profile q := by
    have hm : Tendsto (update q 1) (𝓝 (q 1)) (𝓝 q) := by
      simpa only [update_eq_self] using (hasDerivAt_update q 1 (q 1)).continuousAt.tendsto
    filter_upwards [hm.eventually (C.scale_local h)] with x hx
    rw [hx,raw,update_self]
    exact C.static _ _ (update_of_ne (by decide) _ _) (update_of_ne (by decide) _ _) _
  have hi := hasDerivAt_id' (q 1)
  have hd := ((((hi.const_mul (C.p q)).div_const 2).const_add 1).fun_sub
    (((hi.pow 2).const_mul (C.energy q)).div_const 2)).deriv
  rw [pd,hr.deriv_eq]
  unfold profile velocity
  simp only [Pi.pow_apply] at hd
  rw [hd]
  ring

lemma first {q : Coord} (h : 1/2 < C.raw q) :
    pd 1 C.area q = C.s q * (2 * C.scale q * C.velocity q) := by
  have he := ((pd_spec C.scale_smooth q 1).pow 2).deriv
  simp only [update_eq_self,pow_one, Nat.cast_ofNat,show 2-1 = 1 from rfl] at he
  unfold area
  rw [Fields.pd_product C.hs (C.scale_smooth.pow 2),C.ss.zero 1 (Or.inr rfl),
    zero_mul,zero_add]
  rw [← C.pd_scale h]
  exact congrArg (C.s q * ·) he

lemma second {q : Coord} (h : 1/2 < C.raw q) :
    pd 1 (pd 1 C.area) q = C.s q *
      (2 * C.velocity q ^ 2 - 2 * C.scale q * C.energy q) := by
  have hu : ∀ᶠ z in 𝓝 q, 1/2 < C.raw z :=
    C.raw_smooth.continuous.continuousAt.eventually (Ioi_mem_nhds h)
  have hm : Tendsto (update q 1) (𝓝 (q 1)) (𝓝 q) := by
    simpa only [update_eq_self] using (hasDerivAt_update q 1 (q 1)).continuousAt.tendsto
  have he : (fun t => pd 1 C.area (update q 1 t)) =ᶠ[𝓝 (q 1)]
      fun t => C.s (update q 1 t) * (2 * C.scale (update q 1 t) * C.velocity (update q 1 t)) :=
    (hm.eventually hu).mono fun _ hx => C.first hx
  have hd := ((pd_spec C.hs q 1).fun_mul
    (((pd_spec C.scale_smooth q 1).const_mul 2).fun_mul (pd_spec C.velocity_smooth q 1))).deriv
  rw [pd,he.deriv_eq,hd]
  rw [update_eq_self,C.ss.zero 1 (Or.inr rfl),C.pd_scale h,C.pd_velocity]
  ring

lemma focusing {q : Coord} (h : 1/2 < C.raw q) :
    pd 1 (pd 1 C.area) q = pd 1 C.area q ^ 2 / (2 * C.area q) -
      2 * (C.t q ^ 2 + C.z q ^ 2) := by
  have hs := (C.pos q).ne'
  have hr := (C.scale_pos q).ne'
  rw [C.second h,C.first h,t,z,mul_pow (Real.sqrt _) (C.e q),mul_pow (Real.sqrt _) (C.f q),Real.sq_sqrt (C.scale_pos q).le]
  unfold energy area
  field_simp

lemma corner_rate {q : Coord} (h : q 1 = 0) :
    pd 1 C.area q = C.s q * C.p q := by
  rw [C.first (by rw [C.raw_start h]; norm_num),C.scale_start h,velocity,h]
  ring

end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
