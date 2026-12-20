module

public import NullPenrose.Uniformization.FGFlow
public import NullPenrose.Uniformization.FGEikonal

/-!
# Integration of the angular null generators

For every finite order and every smooth null graph with spacelike boundary
cut, construct the angular flow and its inverse. The auxiliary global field
is tangential on every centered sphere. On an open collar it agrees with
the graph velocity, and the inverse labels are constant along the actual
null generators. The angle error is O(z⁴) in both directions.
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
open NullPenrose.Uniformization.FG.Flow

lemma wall_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    {f : X → E} (hf : ∀ x, ContDiffAt ℝ ∞ f (wall x)) :
    ∃ χ : Scalar, ContDiff ℝ k (χ • f) ∧ HasCompactSupport χ ∧
      ∀ x : Sph, ∀ᶠ y in 𝓝 (wall x), χ y = 1 := by
  let U := {p | ContDiffAt ℝ k f p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p h =>
    (show ContDiffAt ℝ k f p from h).eventually (by simp)
  have hw : IsCompact (range wall) := isCompact_range (by unfold wall cut; fun_prop)
  have hs : range wall ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact contDiffAt_infty.mp (hf x) k
  obtain ⟨D,hD,hK,hU⟩ := exists_compact_between hw ho hs
  obtain ⟨C,hC,hJ,hC'⟩ := exists_compact_between hw isOpen_interior hK
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := k) isOpen_interior hC.isClosed hC'
  have hc : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport,he]
    exact hD.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hD.isClosed)
  refine ⟨χ,?_,hc,fun x => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hd : p ∈ D
    · exact (hχ.contDiffAt (x := p)).smul (hU hd)
    · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hd] with q hq
      have hz : χ q = 0 := by
        apply Function.notMem_support.mp
        rw [he]
        exact fun h => hq (interior_subset h)
      change χ q • f q = 0
      rw [hz,zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hJ (mem_range_self x))] with q hq
    exact (h₁ q).mp (interior_subset hq)

namespace Data

variable (A : Data)

/-- A tangential extension retaining the original angular velocity on the
unit sphere where the null graph equations hold. -/
def projectedVelocity (p : X) : V3 :=
  (p.2 ⬝ᵥ p.2) • A.velocity p - (p.2 ⬝ᵥ A.velocity p) • p.2

lemma projected_tangent (p : X) : p.2 ⬝ᵥ A.projectedVelocity p = 0 := by
  rw [projectedVelocity,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

lemma projected_regular (x : Sph) : ContDiffAt ℝ ∞ A.projectedVelocity (wall x) := by
  have hu (i : J) : ContDiffAt ℝ ∞ (fun p => A.velocity p i) (wall x) :=
    (A.graph.dz.neg.mul (A.smooth_shift i)) x
  have hv : ContDiffAt ℝ ∞ A.velocity (wall x) := contDiffAt_pi.mpr hu
  have h₀ : ContDiffAt ℝ ∞ (fun p : X => p.2 ⬝ᵥ p.2) (wall x) :=
    ContDiffAt.sum fun i _ => (Regular.coord i x).mul (Regular.coord i x)
  have h₁ : ContDiffAt ℝ ∞ (fun p : X => p.2 ⬝ᵥ A.velocity p) (wall x) :=
    ContDiffAt.sum fun i _ => (Regular.coord i x).mul (hu i)
  exact (h₀.smul hv).sub (h₁.smul contDiffAt_snd)

/-- A global extension is used only for ODE existence. The field is exact
in an open collar on the physical side and preserves every angular radius. -/
structure GeneratorFlow (A : Data) (k : ℕ) where
  field : X → V3
  regular : ContDiff ℝ (k+1 : ℕ) field
  tangent : ∀ p, p.2 ⬝ᵥ field p = 0
  near : ∀ᶠ p in collar, field p = A.velocity p
  wall_eq : ∀ x, field (wall x) = A.velocity (wall x)
  flow : FullFlow k (fun p : X => (1,field p))

variable {A}

theorem generatorFlow (hn : A.IsNull) (k : ℕ) : Nonempty (A.GeneratorFlow k) := by
  obtain ⟨χ,hχ,hc,he⟩ := wall_cutoff (k+1) A.projected_regular
  let W := χ • A.projectedVelocity
  have hs : ContDiff ℝ (k+1 : ℕ) (fun p : X => ((1:ℝ),W p)) := contDiff_const.prodMk hχ
  have hc' : HasCompactSupport W := hc.smul_right
  obtain ⟨M,hM⟩ := hχ.continuous.bounded_above_of_compact_support hc'
  have hb (p : X) : ‖((1:ℝ),W p)‖ ≤ max (1:ℝ) M := by
    rw [Prod.norm_mk,norm_one]
    exact max_le_max le_rfl (hM p)
  obtain ⟨Y⟩ := flow_of_bound hs hb
  refine ⟨W,hχ,?_,?_,?_,Y⟩
  · intro p
    change p.2 ⬝ᵥ χ p • A.projectedVelocity p = 0
    rw [dotProduct_smul, projected_tangent,smul_zero]
  · filter_upwards [collar_of_near he, generator hn, forall_sky
      (p := fun p => p.2 ⬝ᵥ p.2 = 1) (fun _ x => pt_dot_self x)] with p h hp h₁
    change χ p • A.projectedVelocity p = _
    rw [h,one_smul,projectedVelocity,h₁,hp.1,one_smul,zero_smul,sub_zero]
  · intro x
    have hv : A.velocity (wall x) = 0 := funext fun i =>
      (velocity_order hn i).vanish (by decide) x
    change χ (wall x) • A.projectedVelocity (wall x) = _
    simp [projectedVelocity,hv]

namespace GeneratorFlow

variable {k : ℕ} (G : A.GeneratorFlow k)

lemma first (p : X) (t : ℝ) : (G.flow.map (p,t)).1 = p.1 + t := by
  have h (s : ℝ) : HasDerivAt (fun t => (G.flow.map (p,t)).1 - (p.1+t)) 0 s := by
    have ht : HasDerivAt (fun t => (G.flow.map (p,t)).1) 1 s :=
      (ContinuousLinearMap.fst ℝ ℝ V3).hasFDerivAt.comp_hasDerivAt s (G.flow.solve p s)
    exact (ht.sub ((hasDerivAt_id' s).const_add p.1)).congr_deriv (sub_self _)
  have hc := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _ => (h t).differentiableAt.differentiableWithinAt) (fun s _ => (h s).deriv)
    (mem_univ t) (mem_univ 0)
  simpa [G.flow.zero,sub_eq_zero] using hc

lemma angular_deriv (p : X) (s : ℝ) : HasDerivAt (fun t => (G.flow.map (p,t)).2)
    (G.field (G.flow.map (p,s))) s :=
  (ContinuousLinearMap.snd ℝ ℝ V3).hasFDerivAt.comp_hasDerivAt s (G.flow.solve p s)

lemma conserve (p : X) (t : ℝ) :
    (G.flow.map (p,t)).2 ⬝ᵥ (G.flow.map (p,t)).2 = p.2 ⬝ᵥ p.2 := by
  let u (s : ℝ) := (G.flow.map (p,s)).2
  let d (s : ℝ) := G.field (G.flow.map (p,s))
  have h (s : ℝ) : HasDerivAt (fun t => u t ⬝ᵥ u t) 0 s := by
    have ht (i : J) : HasDerivAt (fun t => u t i) (d s i) s :=
      (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (G.angular_deriv p s)
    have hs : u s ⬝ᵥ d s = 0 := G.tangent _
    have hz : d s ⬝ᵥ u s = 0 := (dotProduct_comm _ _).trans hs
    have he := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ht i).mul (ht i)
    rw [Finset.sum_add_distrib] at he
    change HasDerivAt _ (d s ⬝ᵥ u s + u s ⬝ᵥ d s) s at he
    rw [hs,hz,add_zero] at he
    exact he
  have hc := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _ => (h t).differentiableAt.differentiableWithinAt) (fun s _ => (h s).deriv)
    (mem_univ t) (mem_univ 0)
  simpa [u,G.flow.zero] using hc

/-- Transport of boundary labels to z and back. -/
def fromWall (p : X) : V3 := (G.flow.map ((0,p.2),p.1)).2
def toWall (p : X) : V3 := (G.flow.map (p,-p.1)).2

lemma from_regular : ContDiff ℝ (k+1 : ℕ) G.fromWall :=
  (G.flow.regular.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)).snd

lemma to_regular : ContDiff ℝ (k+1 : ℕ) G.toWall :=
  (G.flow.regular.comp (contDiff_id.prodMk contDiff_fst.neg)).snd

lemma from_zero (v : V3) : G.fromWall (0,v) = v := by simp [fromWall,G.flow.zero]
lemma to_zero (v : V3) : G.toWall (0,v) = v := by simp [toWall,G.flow.zero]

lemma flow_fromWall (z : ℝ) (v : V3) :
    G.flow.map ((0,v),z) = (z,G.fromWall (z,v)) := by
  apply Prod.ext
  · simp [first]
  rfl

lemma flow_toWall (z : ℝ) (v : V3) :
    G.flow.map ((z,v),-z) = (0,G.toWall (z,v)) := by
  apply Prod.ext
  · simp [first]
  rfl

lemma field_regular : ContDiff ℝ (k+1 : ℕ) (fun p => ((1:ℝ),G.field p)) :=
  contDiff_const.prodMk G.regular

lemma to_from (z : ℝ) (v : V3) :
    G.toWall (z,G.fromWall (z,v)) = v := by
  have h := G.flow.cancel G.field_regular (0,v) z
  rw [flow_fromWall,flow_toWall] at h
  exact congrArg Prod.snd h

lemma from_to (z : ℝ) (v : V3) :
    G.fromWall (z,G.toWall (z,v)) = v := by
  have h := G.flow.cancel G.field_regular (z,v) (-z)
  rw [neg_neg,flow_toWall,flow_fromWall] at h
  exact congrArg Prod.snd h

lemma from_unit (z : ℝ) (x : Sph) : G.fromWall (cut z x) ⬝ᵥ G.fromWall (cut z x) = 1 :=
  (G.conserve (0,pt x) z).trans (pt_dot_self x)

lemma to_unit (z : ℝ) (x : Sph) : G.toWall (cut z x) ⬝ᵥ G.toWall (cut z x) = 1 :=
  (G.conserve (z,pt x) (-z)).trans (pt_dot_self x)

lemma on_sky {u : V3} (hu : u ⬝ᵥ u = 1) : CK.lift u ∈ Sph := by
  obtain ⟨θ,φ,rfl⟩ := NullPenrose.SphereGreenOperator.exists_nVec_eq hu
  exact (skyPt (θ,φ)).property

/-- The endpoint angle change is a diffeomorphism with explicit smooth
ambient extensions in both directions. -/
def remap (z : ℝ) : Sph ≃ₜ Sph where
  toFun x := ⟨CK.lift (G.fromWall (cut z x)),on_sky (G.from_unit z x)⟩
  invFun x := ⟨CK.lift (G.toWall (cut z x)),on_sky (G.to_unit z x)⟩
  left_inv x := Subtype.ext (congrArg CK.lift (G.to_from z (pt x)))
  right_inv x := Subtype.ext (congrArg CK.lift (G.from_to z (pt x)))
  continuous_toFun := (CK.lift.continuous.comp (G.from_regular.continuous.comp
    (continuous_const.prodMk continuous_pt))).subtype_mk _
  continuous_invFun := (CK.lift.continuous.comp (G.to_regular.continuous.comp
    (continuous_const.prodMk continuous_pt))).subtype_mk _

@[simp] lemma remap_pt (z : ℝ) (x : Sph) : pt (G.remap z x) = G.fromWall (cut z x) := rfl
@[simp] lemma remap_inv_pt (z : ℝ) (x : Sph) :
    pt ((G.remap z).symm x) = G.toWall (cut z x) := rfl

lemma derivative (z : ℝ) (x : Sph) : HasDerivAt (fun t => pt (G.remap t x))
    (G.field (cut z (G.remap z x))) z := by
  have h := G.angular_deriv (0,pt x) z
  rw [flow_fromWall] at h
  exact h

theorem solve : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    HasDerivAt (fun t => pt (G.remap t x)) (A.velocity (cut z (G.remap z x))) z := by
  filter_upwards [eventually_collar.mp G.near] with z h x
  exact (G.derivative z x).congr_deriv (h _)

theorem transported : ∀ᶠ p in collar, fderiv ℝ G.toWall p (1,A.velocity p) = 0 := by
  apply eventually_collar.mpr
  filter_upwards [G.solve] with z h x
  obtain ⟨y,rfl⟩ := (G.remap z).surjective x
  have hc := (hasDerivAt_id' z).prodMk (h y)
  have hd := (G.to_regular.differentiable (order_ne k) (cut z (G.remap z y))).hasFDerivAt
  apply (hd.comp_hasDerivAt z hc).unique
  refine (hasDerivAt_const _ (pt y)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact G.to_from t (pt y)

theorem drift (hn : A.IsNull) (i : J) :
    ∃ C > (0:ℝ), ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph,
      |G.fromWall (cut z x) i - pt x i| ≤ C*z^4 ∧
      |G.toWall (cut z x) i - pt x i| ≤ C*z^4 := by
  obtain ⟨C,hC,h⟩ := generator_drift hn i
  obtain ⟨r,hr,he⟩ := collar_Ioo G.near
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT hr] with z hd hz
  have hf (x : Sph) : |G.fromWall (cut z x) i - pt x i| ≤ C*z^4 := by
    have hh (s : ℝ) (hs : s ∈ Icc 0 z) :
        HasDerivAt (fun t => pt (G.remap t x) i)
          (A.velocity (cut s (G.remap s x)) i) s := by
      have hc := (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (G.derivative s x)
      apply hc.congr_deriv
      refine congrArg (fun u : V3 => u i) ?_
      rcases hs.1.eq_or_lt with h₀ | h₀
      · subst s
        exact G.wall_eq _
      exact he s ⟨h₀,hs.2.trans_lt hz.2⟩ _
    have hb := hd (fun t => G.remap t x) hh
    rw [remap_pt,remap_pt, show G.fromWall (cut 0 x) = pt x from G.from_zero _] at hb
    exact hb
  intro x
  refine ⟨hf x,?_⟩
  have ht := hf ((G.remap z).symm x)
  change |G.fromWall (z,G.toWall (z,pt x)) i - G.toWall (z,pt x) i| ≤ _ at ht
  rw [from_to,abs_sub_comm] at ht
  exact ht

end GeneratorFlow

end Data

end NullPenrose.Uniformization.FG
end
