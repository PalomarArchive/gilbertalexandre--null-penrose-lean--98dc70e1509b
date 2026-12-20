module

public import NullPenrose.ShearedComplete.MaxwellDyonic

/-!
# Pulling the charged equality case back to the original affine levels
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



namespace RN.Maxwell

open Gauge NullPenrose.ChargedPenrose

namespace Field

variable (D : Field) (S : Physical)

/-- The charged fields as seen from the original affine foliation. -/
structure Rest (O : Observer) : Prop where
  saturation : S.Saturated
  delay : ∀ x ∈ S2, O.f x * S.u x = S.aC
  pressure : ∀ x ∈ S2, S.p x = 0
  connection : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), tproj x (S.W s x) = (S.u x / (s+S.u x)) • O.b x
  energy : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), S.e s x = (D.totalCharge S / (O.f x * (s + S.u x))^2)^2
  radiation : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), D.t (s,x) = 0
  electric : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), D.p (s,x) = D.Q S / (O.f x * (s + S.u x))^2
  magnetic : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), D.b (s,x) = D.magneticCharge S / (O.f x * (s + S.u x))^2

variable (O : Observer) {x : V3} (hx : x ∈ S2) (s : ℝ)
include hx

lemma radiation_y :
    (field O S D).t (O.f x*s,O.y x) = 0 ↔ D.t (s,x) = 0 := by
  change O.U (O.x (O.y x)) (D.t (O.back (O.f x*s,O.y x))) = 0 ↔ _
  rw [O.forward_back hx,O.xy hx]
  constructor
  · intro h
    rw [← O.dual_action hx (D.t _),h,map_zero]
  · intro h
    rw [h,map_zero]

lemma electric_y (ht : D.t (s,x) = 0) :
    (field O S D).p (O.f x*s,O.y x) = D.p (s,x) := by
  simp [field,carried,O.forward_back hx,current,star,ht]

lemma magnetic_y (ht : D.t (s,x) = 0) :
    (field O S D).b (O.f x*s,O.y x) = D.b (s,x) := by
  simp [field,carried,O.forward_back hx,current,ht]

omit hx in
theorem boost_dyonic : (field O S D).Dyonic (O.physical S) ↔ D.Rest S O := by
  constructor
  · intro h
    have hs := (O.saturation_iff S).mp h.saturation
    have hd (u : V3) (hu : u ∈ S2) : O.f u * S.u u = S.aC := by
      rw [← O.delay_y S hu,h.delay _ (O.yp hu),O.area_invariant]
    have ht (u : V3) (hu : u ∈ S2) (t : ℝ) (hm : t ∈ Icc 0 (S.T u)) : D.t (t,u) = 0 :=
      (radiation_y D S O hu t).mp (h.radiation _ (O.yp hu) _ (O.forward_mem S hu hm))
    refine ⟨hs,hd,?_,?_,?_,ht,?_,?_⟩
    · intro u hu
      have hp := h.pressure _ (O.yp hu)
      rwa [O.pressure_y S hu,mul_eq_zero,or_iff_right (O.fpos u).ne'] at hp
    · intro u hu t hm
      exact (O.torsion_zero_iff S hu hs hm).mp
        (h.connection _ (O.yp hu) _ (O.forward_mem S hu hm))
    · intro u hu t hm
      rw [← O.energy_y S hu hs hm,h.energy _ (O.yp hu) _ (O.forward_mem S hu hm),
        boost_total,O.area_invariant,mul_add,hd u hu]
    · intro u hu t hm
      rw [← electric_y D S O hu t (ht u hu t hm),h.electric _ (O.yp hu) _ (O.forward_mem S hu hm),
        boost_charge,O.area_invariant,mul_add,hd u hu]
    · intro u hu t hm
      rw [← magnetic_y D S O hu t (ht u hu t hm),h.magnetic _ (O.yp hu) _ (O.forward_mem S hu hm),
        boost_magnetic,O.area_invariant,mul_add,hd u hu]
  · intro h
    refine ⟨(O.saturation_iff S).mpr h.saturation,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [O.sphere_iff]
      intro u hu
      rw [O.delay_y S hu,O.area_invariant,h.delay u hu]
    · rw [O.sphere_iff]
      intro u hu
      rw [O.pressure_y S hu,h.pressure _ hu,mul_zero]
    · rw [O.branch_iff S]
      intro u hu t hm
      exact (O.torsion_zero_iff S hu h.saturation hm).mpr (h.connection _ hu _ hm)
    · rw [O.branch_iff S]
      intro u hu t hm
      rw [O.energy_y S hu h.saturation hm,h.energy _ hu _ hm,
        boost_total,O.area_invariant,mul_add,h.delay _ hu]
    · rw [O.branch_iff S]
      intro u hu t hm
      exact (radiation_y D S O hu t).mpr (h.radiation _ hu _ hm)
    · rw [O.branch_iff S]
      intro u hu t hm
      rw [electric_y D S O hu t (h.radiation _ hu _ hm),h.electric _ hu _ hm,
        boost_charge,O.area_invariant,mul_add,h.delay _ hu]
    · rw [O.branch_iff S]
      intro u hu t hm
      rw [magnetic_y D S O hu t (h.radiation _ hu _ hm),h.magnetic _ hu _ hm,
        boost_magnetic,O.area_invariant,mul_add,h.delay _ hu]

omit hx in
theorem charged_pair {ν : ℝ} (hD : D.Equations S) (hν : 0 ≤ ν) :
    2 * threshold S D ν ≤ SkyMomentum.pair O.v O.t (measured S D ν) := by
  have h := ScreenMetric.charge_bound hν _ _ (transformed S D O hD)
  rw [boost_threshold] at h
  rw [pair_eq]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

omit hx in
theorem charged_pair_eq {ν : ℝ} (hD : D.Equations S) (hν : 0 ≤ ν) :
    SkyMomentum.pair O.v O.t (measured S D ν) = 2 * threshold S D ν ↔
    ChargedPenrose.ae ν (D.totalCharge S) ≤ S.aC ∧ D.Rest S O := by
  rw [pair_eq,mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),← boost_threshold O,
    dyonic_iff (transformed S D O hD) hν,boost_total,O.area_invariant,boost_dyonic]

omit hx in
theorem invariant_iff {ν : ℝ} (hD : D.Equations S) (hν : 0 ≤ ν) :
    SkyMomentum.energy (measured S D ν) =
      √(‖SkyMomentum.dipole (measured S D ν)‖ ^ 2 + threshold S D ν ^ 2) ↔
    ChargedPenrose.ae ν (D.totalCharge S) ≤ S.aC ∧ ∃ U : Observer, D.Rest S U := by
  rw [SkyMomentum.invariant_eq_iff (continuous_measured S D ν) (threshold_pos S D hν)
    (fun v hv t => D.charged_pair S ⟨v,t,hv⟩ hD hν)]
  constructor
  · rintro ⟨v,t,hv,h⟩
    obtain ⟨ha,hr⟩ := (D.charged_pair_eq S ⟨v,t,hv⟩ hD hν).mp h
    exact ⟨ha,_,hr⟩
  · rintro ⟨ha,U,hr⟩
    exact ⟨U.v,U.t,U.unit,(D.charged_pair_eq S U hD hν).mpr ⟨ha,hr⟩⟩

end Field

end RN.Maxwell

end

end NullPenrose.ShearedFit
