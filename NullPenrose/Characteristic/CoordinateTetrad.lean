module

public import NullPenrose.Characteristic.GaugeScreen

/-!
# Null tetrads and inverse metric contractions

A null tetrad is any oriented-in-time pair of null vectors with
product −1 and two orthonormal vectors in their common orthogonal
plane. The five-dimensional ambient representation includes the
sphere's radial kernel, which is removed before taking traces.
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

open Gaussian.Normal (N)

structure Tetrad where
  l : Event
  n : Event
  u : Event
  v : Event

namespace Tetrad

structure Valid (T : Tetrad) (M : Raw) (y : Event) : Prop where
  hx : y.2.2 ∈ S2
  hl : Tan y.2.2 T.l
  hn : Tan y.2.2 T.n
  hu : Tan y.2.2 T.u
  hv : Tan y.2.2 T.v
  ll : M.g y T.l T.l = 0
  ln : M.g y T.l T.n = -1
  lu : M.g y T.l T.u = 0
  lv : M.g y T.l T.v = 0
  nn : M.g y T.n T.n = 0
  nu : M.g y T.n T.u = 0
  nv : M.g y T.n T.v = 0
  uu : M.g y T.u T.u = 1
  uv : M.g y T.u T.v = 0
  vv : M.g y T.v T.v = 1

variable (T : Tetrad)

def pack (y : Event) : Event →ₗ[ℝ] Event where
  toFun a := a.1 • T.l + a.2.1 • T.n + a.2.2 0 • T.u + a.2.2 1 • T.v + a.2.2 2 • N y
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul]
    abel
  map_smul' := by
    intro r a
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,smul_smul,smul_add,
      RingHom.id_apply]

def read (M : Raw) (y a : Event) : Event :=
  (-M.g y a T.n, -M.g y a T.l, ![M.g y a T.u,M.g y a T.v,a.2.2 ⬝ᵥ y.2.2])

def contract (f g : Event → ℝ) :=
  f T.u * g T.u + f T.v * g T.v - f T.l * g T.n - f T.n * g T.l

lemma contract_symm (f g : Event → ℝ) : T.contract f g = T.contract g f := by
  unfold contract
  ring

lemma contract_add (f g h : Event → ℝ) :
    T.contract (fun v => f v + g v) h = T.contract f h + T.contract g h := by
  unfold contract
  ring

lemma contract_add' (f g h : Event → ℝ) :
    T.contract h (fun v => f v + g v) = T.contract h f + T.contract h g := by
  unfold contract
  ring

namespace Valid

variable {T} {M : Raw} {y : Event} (H : T.Valid M y)

include H

lemma nl : M.g y T.n T.l = -1 := (M.symm ..).trans H.ln
lemma ul : M.g y T.u T.l = 0 := (M.symm ..).trans H.lu
lemma vl : M.g y T.v T.l = 0 := (M.symm ..).trans H.lv
lemma un : M.g y T.u T.n = 0 := (M.symm ..).trans H.nu
lemma vn : M.g y T.v T.n = 0 := (M.symm ..).trans H.nv
lemma vu : M.g y T.v T.u = 0 := (M.symm ..).trans H.uv

lemma normal (a : Event) : M.g y (N y) a = 0 := M.normal y H.hx _
lemma nt (a : Event) : M.g y a (N y) = 0 := (M.symm ..).trans (H.normal a)

lemma read_pack : LeftInverse (T.read M y) (T.pack y) := by
  intro a
  have hl : T.l.2.2 ⬝ᵥ y.2.2 = 0 := H.hl
  have hn : T.n.2.2 ⬝ᵥ y.2.2 = 0 := H.hn
  have hu : T.u.2.2 ⬝ᵥ y.2.2 = 0 := H.hu
  have hv : T.v.2.2 ⬝ᵥ y.2.2 = 0 := H.hv
  have hx : (N y).2.2 ⬝ᵥ y.2.2 = 1 := H.hx
  simp only [read,pack,LinearMap.coe_mk, AddHom.coe_mk,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,H.normal,H.ll,H.ln,H.lu,H.lv,H.nl,H.nn,H.nu,H.nv,H.ul,H.un,H.uu,H.uv,
    H.vl,H.vn,H.vu,H.vv,Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,
    hl,hn,hu,hv,hx,mul_zero,mul_one,mul_neg,add_zero,zero_add,neg_neg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext i
  fin_cases i <;> rfl

lemma pack_read (a : Event) : T.pack y (T.read M y a) = a := by
  obtain ⟨b,rfl⟩ := (LinearMap.surjective_of_injective H.read_pack.injective) a
  rw [H.read_pack b]

lemma reconstruct (a : Event) :
    -(M.g y a T.n) • T.l + -(M.g y a T.l) • T.n +
      M.g y a T.u • T.u + M.g y a T.v • T.v = a - (a.2.2 ⬝ᵥ y.2.2) • N y := by
  apply eq_sub_iff_add_eq.mpr
  exact H.pack_read a

lemma contract_metric (f : Event →ₗ[ℝ] ℝ) (a : Event) :
    T.contract f (M.g y a) = f a - (a.2.2 ⬝ᵥ y.2.2) * f (N y) := by
  have he := congrArg f (H.reconstruct a)
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at he
  rw [contract,← he]
  ring

lemma contract_pair (a b : Event) : T.contract (M.g y a) (M.g y b) = M.g y a b := by
  have hh := H.contract_metric (M.g y a).toLinearMap b
  change _ = M.g y a b - _ * M.g y a (N y) at hh
  rwa [H.nt,mul_zero,sub_zero] at hh

end Valid

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
