module

public import NullPenrose.Characteristic.CutGeometry

/-!
# A null tetrad along the terminal cut

The normalized conjugate null normal is the unique null vector with
the required null pairing and orthogonality to the two cut directions.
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

namespace Affine

lemma normal_unique {T : Tetrad} {M : Raw} {y a : Event} (h : T.Valid M y)
    (ha : Tan y.2.2 a) (hh : M.g y a a = 0) (hl : M.g y a T.l = -1)
    (hu : M.g y a T.u = 0) (hv : M.g y a T.v = 0) : a = T.n := by
  have he := h.reconstruct a
  unfold Tan at ha
  rw [hu,hv,hl,ha,zero_smul,zero_smul,zero_smul,add_zero,add_zero,
    sub_zero,neg_neg,one_smul] at he
  have hd := congrArg (M.g y a) he
  rw [map_add,map_smul,hl,hh,smul_eq_mul] at hd
  have hn : M.g y a T.n = 0 := by linarith only [hd]
  rw [hn,neg_zero,zero_smul,zero_add] at he
  exact he.symm

namespace Sky

variable {G : Geometry} (S : Sky G)

def unitVector (x v : V3) := (S.R x)⁻¹ • S.V x v

def cutFrame (x u v : V3) : Tetrad :=
  ⟨S.outgoing x,S.normal x,S.unitVector x u,S.unitVector x v⟩

variable {x : V3} (hx : x ∈ S2)
include hx

lemma unitVector_tan {u : V3} (hu : u ⬝ᵥ x = 0) :
    Tan (S.cut x).2.2 (S.unitVector x u) := by
  have ht := S.V_tan hx hu
  unfold Tan at ht ⊢
  rw [unitVector,Prod.smul_snd,Prod.smul_snd,smul_dotProduct,ht,smul_zero]

lemma V_pair {u v : V3} (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    G.M.g (S.cut x) (S.unitVector x u) (S.unitVector x v) = u ⬝ᵥ v := by
  simp only [unitVector,map_smul,smul_apply,smul_eq_mul,S.induced hx hu hv]
  field_simp [(S.R_pos x).ne']

lemma unit_orthogonal {u : V3} (hu : u ⬝ᵥ x = 0) :
    G.M.g (S.cut x) (S.normal x) (S.unitVector x u) = 0 := by
  rw [unitVector,map_smul,S.normal_orthogonal hx hu,smul_zero]

lemma unit_outgoing (u : V3) : G.M.g (S.cut x) (S.outgoing x) (S.unitVector x u) = 0 := by
  rw [outgoing,map_smul,smul_apply,(S.cut_split hx).hl]
  simp [unitVector,V]

lemma outgoing_null : G.M.g (S.cut x) (S.outgoing x) (S.outgoing x) = 0 := by
  rw [outgoing,map_smul,map_smul,smul_apply,(S.cut_split hx).hl]
  simp [ell]

omit hx in
lemma cutFrame_valid {u v : V3} (F : Frame u v x) :
    (S.cutFrame x u v).Valid G.M (S.cut x) := by
  have ht : Tan (S.cut x).2.2 (S.outgoing x) := by simp [Tan,outgoing,ell]
  exact ⟨S.sky F.hxx,ht,S.normal_tan F.hxx,S.unitVector_tan F.hxx F.hux,
    S.unitVector_tan F.hxx F.hvx,S.outgoing_null F.hxx,(G.M.symm ..).trans (S.normal_pair F.hxx),
    S.unit_outgoing F.hxx u,S.unit_outgoing F.hxx v,S.normal_null F.hxx,
    S.unit_orthogonal F.hxx F.hux,S.unit_orthogonal F.hxx F.hvx,
    (S.V_pair F.hxx F.hux F.hux).trans F.hu,(S.V_pair F.hxx F.hux F.hvx).trans F.huv,
    (S.V_pair F.hxx F.hvx F.hvx).trans F.hv⟩

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
