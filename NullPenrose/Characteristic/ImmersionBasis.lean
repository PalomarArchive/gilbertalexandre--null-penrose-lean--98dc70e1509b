module

public import NullPenrose.Characteristic.ImmersionAmbient

/-!
# Completeness of the pushed-forward ambient frame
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

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Basis4

variable (T : Basis4 E)

def pack : (Fin 4 → ℝ) →ₗ[ℝ] E where
  toFun a := a 0 • T.l + a 1 • T.n + a 2 • T.u + a 3 • T.v
  map_add' := by
    intro a b
    simp only [Pi.add_apply,add_smul]
    abel
  map_smul' := by
    intro r a
    simp only [Pi.smul_apply,smul_eq_mul,smul_smul,smul_add,RingHom.id_apply]

def read (M : Ambient E) (y a : E) : Fin 4 → ℝ :=
  ![-M.g y a T.n, -M.g y a T.l, M.g y a T.u,M.g y a T.v]

namespace Valid
variable {T} {M : Ambient E} {y : E} (H : T.Valid M y)
include H

lemma nl : M.g y T.n T.l = -1 := (M.symm ..).trans H.ln
lemma ul : M.g y T.u T.l = 0 := (M.symm ..).trans H.lu
lemma vl : M.g y T.v T.l = 0 := (M.symm ..).trans H.lv
lemma un : M.g y T.u T.n = 0 := (M.symm ..).trans H.nu
lemma vn : M.g y T.v T.n = 0 := (M.symm ..).trans H.nv
lemma vu : M.g y T.v T.u = 0 := (M.symm ..).trans H.uv

lemma read_pack : LeftInverse (T.read M y) T.pack := by
  intro a
  simp only [read,pack,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,H.ll,H.ln,H.lu,H.lv,H.nl,H.nn,H.nu,H.nv,H.ul,H.un,H.uu,H.uv,
    H.vl,H.vn,H.vu,H.vv,mul_zero,mul_one,mul_neg,add_zero,zero_add,neg_neg]
  ext i
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4)
include hd

lemma pack_read (a : E) : T.pack (T.read M y a) = a := by
  have he : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ E := by simp [hd]
  obtain ⟨b,rfl⟩ := LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    |>.mp H.read_pack.injective a
  rw [H.read_pack b]

lemma contract_metric (f : E →ₗ[ℝ] ℝ) (a : E) :
    T.contract f (M.g y a) = f a := by
  have he : f ((-M.g y a T.n) • T.l + (-M.g y a T.l) • T.n +
      M.g y a T.u • T.u + M.g y a T.v • T.v) = f a := congrArg f (H.pack_read hd a)
  simp only [map_add,map_smul,smul_eq_mul] at he
  rw [contract,← he]
  ring

lemma contract_pair (a b : E) : T.contract (M.g y a) (M.g y b) = M.g y a b :=
  H.contract_metric hd (M.g y a).toLinearMap b

end Valid
end Basis4

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
