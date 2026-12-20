module

public import NullPenrose.Restart.CornerGaugeWave

/-!
# Vanishing gauge errors recover the full Einstein–Maxwell equations
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace GaugeWave

open RadialChart (ricci einstein stress pd)

variable {g H : Coord → Mat} {C : Coord → Coord} {Υ : Coord → ℝ}
    {ν : ℝ} {p : Slice} {q : Coord}

theorem einstein_iff (h : Gauge.Regular g q) :
    einstein g ν q = stress (g q) (H q) ↔
      ricci g q = stress (g q) (H q) - (3*ν) • g q := by
  have hv : (Gauge.inv g q * ricci g q).trace = RadialChart.scalar g q :=
    Gauge.tr_apply h _
  have hh : (Gauge.inv g q * stress (g q) (H q)).trace = 0 := by
    rw [Gauge.stress_energy h,Gauge.tr_energy h]
  constructor
  · intro he
    rw [← he,einstein,Matrix.mul_sub,Matrix.mul_smul,trace_sub,hv,trace_smul,
      Gauge.tr_metric h,smul_eq_mul] at hh
    have hs : RadialChart.scalar g q / 2 + 3*ν = -(3*ν) := by linarith
    rw [← he,einstein,hs,neg_smul]
    abel
  intro he
  have hs : RadialChart.scalar g q / 2 + 3*ν = -(3*ν) := by
    rw [he,Matrix.mul_sub,Matrix.mul_smul,trace_sub,hh,trace_smul,
      Gauge.tr_metric h,smul_eq_mul] at hv
    linarith
  rw [einstein,hs,neg_smul,he]
  abel

theorem reduced_iff (h : Gauge.Regular g q) (hc : C q = 0)
    (hd : ∀ i j, pd i (fun z => C z j) q = 0) (hu : ∀ i, pd i Υ q = 0) :
    ReducedAt g H ν C Υ q ↔
      current4 g H q = 0 ∧ einstein g ν q = stress (g q) (H q) := by
  have hx (i j : Index) : covDeriv g C q i j = 0 := by simp [covDeriv,hc,hd]
  rw [einstein_iff h]
  constructor
  · intro he
    constructor
    · funext i
      rw [he.maxwell,hu,neg_zero]
      rfl
    ext i j
    rw [he.einstein,hx,hx,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rintro ⟨he,hs⟩
  refine ⟨fun i j => ?_,fun i => ?_⟩
  · rw [hs,hx,hx,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,hu,neg_zero]
  rfl

theorem pd_zero {S : Set Slice} (hs : closure (interior S) = S)
    {a : Coord → ℝ} (ha : ContDiffAt ℝ ∞ a (toChart p))
    (hz : ∀ z ∈ S, a (toChart z) = 0) (hp : p ∈ S) (i : Index) :
    pd i a (toChart p) = 0 := by
  rw [Gauge.pd_identify (ha.differentiableAt (by simp))]
  apply closed_eq (f := NullPenrose.Curvature.pd i a ∘ toChart) (g := fun _ => 0) hs hp
    ((Gauge.pd_smooth ha i).continuousAt.comp toChart.continuous.continuousAt) continuousAt_const
  intro y hy
  have he : a =ᶠ[𝓝 (toChart y)] fun _ => 0 := by
    have hm : ∀ᶠ z in 𝓝 (toChart y), fromChart z ∈ S :=
      fromChart.continuous.continuousAt (show S ∈ 𝓝 (fromChart (toChart y)) by
        rw [from_to];exact mem_interior_iff_mem_nhds.mp hy)
    filter_upwards [hm] with z h
    simpa only [to_from] using hz _ h
  rw [Function.comp_apply,NullPenrose.Curvature.pd,he.fderiv_eq,fderiv_fun_const]
  rfl

theorem recover {S : Set Slice} (hs : closure (interior S) = S)
    (h : ∀ p ∈ S, ReducedField g H ν C Υ p) (hz : ∀ p ∈ S, state C Υ (toChart p) = 0) :
    ∀ p ∈ S, EinsteinMaxwellAt g H ν (toChart p) := by
  intro p hp
  have hh := h p hp
  have hc (q) (hq : q ∈ S) : C (toChart q) = 0 := congrArg Prod.fst (hz q hq)
  have hΥ (q) (hq : q ∈ S) : Υ (toChart q) = 0 := congrArg Prod.snd (hz q hq)
  have hd (i j : Index) : pd i (fun z => C z j) (toChart p) = 0 :=
    pd_zero hs (contDiffAt_pi.mp hh.covector j)
      (fun q hq => congrFun (hc q hq) j) hp i
  have he := (reduced_iff hh.regular (hc p hp) hd
    (pd_zero hs hh.scalar hΥ hp)).mp hh.reduced
  exact ⟨hh.nonsingular,hh.symmetric.self_of_nhds,hh.skew.self_of_nhds,
    hh.closed,he.1,he.2⟩

end GaugeWave

end Chart

end

end NullPenrose.Characteristic.Goursat
