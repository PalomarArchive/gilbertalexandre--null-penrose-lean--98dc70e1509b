module

public import NullPenrose.Characteristic.CoordinateContraction

/-!
# Multilinearity of curvature in any null tetrad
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

namespace Tetrad

variable (T : Tetrad) (M : Raw) (y : Event)

lemma k_add (a b c d : Event) :
    M.K y (a+b) c d = M.K y a c d + M.K y b c d := by
  simp only [Raw.K,Raw.d,map_add,add_apply]
  ring

lemma k_smul (r : ℝ) (a c d : Event) :
    M.K y (r • a) c d = r * M.K y a c d := by
  simp only [Raw.K,Raw.d,map_smul,smul_apply,smul_eq_mul]
  ring

lemma k_add' (a b c d : Event) :
    M.K y a (b+c) d = M.K y a b d + M.K y a c d := by
  rw [M.K_symm,k_add,M.K_symm _ b,M.K_symm _ c]

lemma k_smul' (r : ℝ) (a c d : Event) :
    M.K y a (r • c) d = r * M.K y a c d := by
  rw [M.K_symm,k_smul,M.K_symm]

lemma R1 (b c d : Event) :
    IsLinearMap ℝ (fun a => T.R M y a b c d) := by
  constructor
  · intro u v
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_add,
      Prod.snd_add,add_dotProduct,horizontal_add,map_add,add_apply]
    ring
  · intro r u
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_smul,
      Prod.smul_snd,smul_dotProduct,horizontal_smul,map_smul,smul_apply,smul_eq_mul]
    ring


lemma R2 (a c d : Event) :
    IsLinearMap ℝ (fun b => T.R M y a b c d) := by
  constructor
  · intro u v
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_add,
      Prod.snd_add,add_dotProduct,horizontal_add,map_add,add_apply]
    ring
  · intro r u
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_smul,
      Prod.smul_snd,smul_dotProduct,horizontal_smul,map_smul,smul_apply,smul_eq_mul]
    ring


lemma R3 (a b d : Event) :
    IsLinearMap ℝ (fun c => T.R M y a b c d) := by
  constructor
  · intro u v
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_add',
      Prod.snd_add,dotProduct_add,horizontal_add,map_add,add_apply]
    ring
  · intro r u
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_smul',
      Prod.smul_snd,dotProduct_smul,horizontal_smul,map_smul,smul_apply,smul_eq_mul]
    ring


lemma R4 (a b c : Event) :
    IsLinearMap ℝ (fun d => T.R M y a b c d) := by
  constructor
  · intro u v
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_add',
      Prod.snd_add,dotProduct_add,horizontal_add,map_add,add_apply]
    ring
  · intro r u
    simp only [R,Raw.G,Raw.dd,Raw.d,inner,Raw.Q,contract,k_smul',
      Prod.smul_snd,dotProduct_smul,horizontal_smul,map_smul,smul_apply,smul_eq_mul]
    ring

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
