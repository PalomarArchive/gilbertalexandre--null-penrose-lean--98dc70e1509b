module

public import NullPenrose.Uniformization.FGGermFlow


/-!
# Compactified metric for the local characteristic construction

The FG metric extends to a smooth nondegenerate bilinear form in the ambient
angular variables near the boundary sphere. We only require symmetry of the
angular block on the sphere itself.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK

open Matrix

namespace Geodesic


abbrev Covector := Cyl →L[ℝ] ℝ
abbrev Form := Cyl →L[ℝ] Covector

/-- The ambient angular extension is symmetrized to allow unconstrained
differentiation. On the sphere this agrees with the FG metric. -/
def pair (A : Data) (c u v : Cyl) := (A.metric c u v + A.metric c v u) / 2

variable (A : Data)

lemma pair_symm (c u v : Cyl) : pair A c u v = pair A c v u := by
  rw [pair,pair,add_comm]

lemma pair_add (c u v w : Cyl) : pair A c (u+v) w = pair A c u w + pair A c v w := by
  simp only [pair,Data.metric,Prod.fst_add,Prod.snd_add,mulVec_add,
    add_dotProduct,dotProduct_add]
  ring

lemma pair_smul (c u v : Cyl) (r : ℝ) : pair A c (r • u) v = r * pair A c u v := by
  simp only [pair,Data.metric,Prod.smul_fst,Prod.smul_snd,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

def form (c : Cyl) : Form :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => LinearMap.toContinuousLinearMap {
      toFun := pair A c u
      map_add' := by
        intro v w
        rw [pair_symm,pair_add,pair_symm A _ v,pair_symm A _ w]
      map_smul' := by
        intro r v
        rw [pair_symm,pair_smul,pair_symm A _ v]
        rfl
    }
    map_add' := fun a b => ContinuousLinearMap.ext (pair_add A c a b)
    map_smul' := fun r a => ContinuousLinearMap.ext (fun b => pair_smul A c a b r)
  }

lemma symmetric (c u v : Cyl) : form A c u v = form A c v u := pair_symm A c u v

lemma on_sphere (z t : ℝ) (x : Sph) (u v : Cyl) :
    form A (z,t,pt x) u v = A.metric (z,t,pt x) u v := by
  have hs : (A.gaa (z,t,pt x))ᵀ = A.gaa (z,t,pt x) := by
    rw [Data.gaa,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
      transpose_one,(A.symm z t x).eq]
  have he : v.2.2 ⬝ᵥ A.gaa (z,t,pt x) *ᵥ u.2.2 =
      u.2.2 ⬝ᵥ A.gaa (z,t,pt x) *ᵥ v.2.2 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  change pair A _ u v = _
  rw [pair,Data.metric,Data.metric,he]
  ring

def origin (A : Data) (x : V3) : Cyl := (0,A.t₀,x)

lemma at_zero (x : V3) (u v : Cyl) :
    form A (origin A x) u v = u.1*v.1-u.2.1*v.2.1 + u.2.2 ⬝ᵥ v.2.2 := by
  change pair A _ u v = _
  simp [pair,origin,Data.metric,Data.gtt,Data.gta,Data.gaa,minus,plus,
    dotProduct_comm v.2.2 u.2.2]
  ring

lemma metric_smooth (x : Sph) (u v : Cyl) :
    ContDiffAt ℝ ∞ (fun c => A.metric c u v) (origin A (pt x)) := by
  let p := origin A (pt x)
  have hz : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ A.gtt p :=
    ((contDiffAt_const.add ((hz.pow 2).div_const 4)).pow 2).neg.add
      ((hz.pow 3).mul (A.tt_smooth x))
  have hd (w : V3) : ContDiffAt ℝ ∞ (fun c => A.gta c ⬝ᵥ w) p := by
    unfold dotProduct
    apply ContDiffAt.sum
    intro i _
    exact ((hz.pow 3).mul (A.ta_smooth i x)).mul contDiffAt_const
  have ha : ContDiffAt ℝ ∞ (fun c => u.2.2 ⬝ᵥ A.gaa c *ᵥ v.2.2) p := by
    unfold Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.sum
    intro j _
    exact ((((contDiffAt_const.sub ((hz.pow 2).div_const 4)).pow 2).mul contDiffAt_const).add
      ((hz.pow 3).mul (A.aa_smooth i j x))).mul contDiffAt_const
  exact (((contDiffAt_const.add ((ht.mul contDiffAt_const).mul contDiffAt_const)).add
    (contDiffAt_const.mul (hd _))).add (contDiffAt_const.mul (hd _))).add ha

lemma form_smooth (x : Sph) : ContDiffAt ℝ ∞ (form A) (origin A (pt x)) := by
  refine contDiffWithinAt_clm_apply.mpr fun u => contDiffWithinAt_clm_apply.mpr fun v => ?_
  exact ((metric_smooth A x u v).add (metric_smooth A x v u)).div_const 2

def recover (L : Covector) : Cyl :=
  (L (1,0,0),-L (0,1,0),fun i => L (0,0,axis i))

lemma recover_pair (x : V3) (u : Cyl) : recover (form A (origin A x) u) = u := by
  ext i <;> simp [recover,at_zero,axis]

lemma recover_apply (x : V3) (L : Covector) : form A (origin A x) (recover L) = L := by
  refine ContinuousLinearMap.ext (fun v => ?_)
  have he : v = v.1 • ((1,0,0) : Cyl) + v.2.1 • ((0,1,0) : Cyl) +
      ∑ i : J, v.2.2 i • ((0,0,axis i) : Cyl) := by
    ext i <;> simp [axis,Pi.single_apply,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
  rw [at_zero,recover]
  conv_rhs => rw [he]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,dotProduct]
  simp_rw [mul_comm (L _)]
  ring

def wallEquiv (x : V3) : Cyl ≃L[ℝ] Covector :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (form A (origin A x)).toLinearMap
    invFun := recover
    left_inv := recover_pair A x
    right_inv := recover_apply A x
  }

lemma inv_wall (x : V3) : (form A (origin A x)).IsInvertible := ⟨wallEquiv A x,rfl⟩

lemma inverse_regular (x : Sph) :
    ContDiffAt ℝ ∞ (fun c => (form A c).inverse) (origin A (pt x)) :=
  (inv_wall A (pt x)).contDiffAt_map_inverse.comp _ (form_smooth A x)

lemma invertible_near (x : Sph) : ∀ᶠ c in 𝓝 (origin A (pt x)), (form A c).IsInvertible :=
  (form_smooth A x).continuousAt.eventually (inv_wall A (pt x)).eventually_nhds

lemma raising {c : Cyl} (h : (form A c).IsInvertible) (u : Covector) :
    form A c ((form A c).inverse u) = u := by
  generalize form A c = T at *
  obtain ⟨e,rfl⟩ := h
  simp

end Geodesic

end NullPenrose.Uniformization.FG
end
