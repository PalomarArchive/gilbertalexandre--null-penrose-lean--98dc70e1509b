module

public import NullPenrose.Uniformization.FGEikonal

/-!
# Angular metric and cylinder derivatives

Take derivatives of the actual compact metric coefficients before
substituting the graph. The tensor H evaluated on the graph may then
be replaced by its value at constant boundary time to first order.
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

lemma P_idem (z : ℝ) (x : Sph) : P (cut z x) * P (cut z x) = P (cut z x) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, P_mulVec, P_mulVec]
  exact project_eq (project_tan x _)

lemma P_right {B : Mat} {p : X} (h : B *ᵥ p.2 = 0) : B * P p = B := by
  rw [P,mul_sub,mul_one, Matrix.mul_vecMulVec,h]
  simp

lemma P_left {B : Mat} {p : X} (hs : B.IsSymm) (h : B *ᵥ p.2 = 0) : P p * B = B := by
  rw [P,sub_mul,one_mul, Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,hs.eq,h]
  simp

/-- Compress a matrix to its two tangential slots. -/
def squash (Q : Tensor) (p : X) : Mat := P p * Q p * P p

lemma squash_tangent {p : X} {u v : V3} (hu : p.2 ⬝ᵥ u = 0) (hv : p.2 ⬝ᵥ v = 0) (Q : Tensor) :
    u ⬝ᵥ squash Q p *ᵥ v = u ⬝ᵥ Q p *ᵥ v := by
  rw [squash, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, P_mulVec p v,project_eq hv,
    dotProduct_mulVec, ← Matrix.mulVec_transpose,(P_symm p).eq,P_mulVec,project_eq hu]

lemma smooth_squash {Q : Tensor} (hq : SmoothTensor Q) : SmoothTensor (squash Q) :=
  (smooth_P.mul hq).mul smooth_P

lemma squash_agree {Q B : Tensor} {k : ℕ}
    (h : ∀ i j, Agree k (fun p => Q p i j) (fun p => B p i j)) (i j : J) :
    Agree k (fun p => squash Q p i j) (fun p => squash B p i j) :=
  Agree.sum fun a => (Agree.sum fun b => (Agree.refl k (smooth_P i b)).mul (h b a)).mul
    (Agree.refl k (smooth_P a j))

namespace Data

variable {A : Data}

/-- The graph metric after removing the pure AdS round factor has an
order-three smooth perturbation. -/
theorem Q_order (hn : A.IsNull) (i j : J) :
    Agree 3 (fun p => A.Q p i j) (fun p => minus p.1 ^ 2 * (1 : Mat) i j) := by
  have ht : ∀ i, Flat 3 (fun p => A.tilt p i) := fun i =>
    (tilt_order hn i).lower (by decide)
  have he := (Flat.zpow 3).mul_right (A.on_graph_regular (A.aa_smooth i j))
  have hb := ((he.add ((ht i).mul_right (A.smooth_gta j))).add
    ((ht j).mul_left (A.smooth_gta i))).add
    (((ht i).mul_right (A.smooth_tilt j)).mul_left A.smooth_gtt)
  have hu := (regular_minus.pow 2).mul (Regular.const ((1 : Mat) i j))
  refine ⟨A.smooth_Q i j,hu,hb.congr ((A.smooth_Q i j).sub hu) ?_⟩
  exact Eventually.of_forall fun p => by
    simp only [Q,gaa,Matrix.smul_apply,Matrix.add_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    rw [show (A.atGraph p).1 = p.1 from rfl]
    ring

lemma Q_round (hn : A.IsNull) (i j : J) :
    Agree 2 (fun p => A.Q p i j) (fun _ => (1 : Mat) i j) := by
  have hf := (Q_order hn i j).lower (by decide : 2 ≤ 3)
  refine hf.trans ⟨hf.right, Regular.const _, ?_⟩
  have h := (Flat.zpow 2).mul_right ((((Regular.z.pow 2).div_const 16).sub
    (Regular.const (1/2))).mul (Regular.const ((1 : Mat) i j)))
  refine h.congr (hf.right.sub (Regular.const _)) (Eventually.of_forall fun _ => ?_)
  unfold minus
  ring

lemma inverse_round (hn : A.IsNull) (i j : J) :
    Agree 2 (fun p => A.inverse p i j) (fun _ => (1 : Mat) i j) :=
  A.smooth_Q.inv_estimate (by decide) (Q_round hn) i j

lemma Q_angular (hn : A.IsNull) (l i j : J) :
    Flat 3 (da l (fun p => A.Q p i j)) :=
  (Q_order hn i j).da_flat (fun _ _ _ => rfl) l

lemma squash_Q_eq (A : Data) :
    ∀ᶠ p in collar, squash A.Q p = A.Q p - minus p.1 ^ 2 • vecMulVec p.2 p.2 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.Q_radial] with z hz
  intro x
  let p := cut z x
  have hP : P p * A.Q p = A.Q p - minus p.1 ^ 2 • vecMulVec p.2 p.2 := by
    rw [P, sub_mul, one_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      (A.Q_symm z x).eq, hz x]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  change P p * A.Q p * P p = _
  rw [P_right (show (P p * A.Q p) *ᵥ p.2 = 0 from by
    rw [← Matrix.mulVec_mulVec,hz x, Matrix.mulVec_smul, show P p *ᵥ (cut z x).2 = 0 from P_self z x,smul_zero])]
  exact hP

/-- Derivative at fixed cylinder coordinates and fixed tangent vectors,
evaluated at the graph point only afterwards. -/
def partialAt (A : Data) (d : Cyl) (f : Cyl → ℝ) (p : X) : ℝ :=
  fderiv ℝ f (A.atGraph p) d

def radialDir : Cyl := (1,0,0)
def timeDir : Cyl := (0,1,0)

lemma regular_partial (A : Data) (d : Cyl) {f : Cyl → ℝ}
    (hf : ∀ x : Sph, ContDiffAt ℝ ∞ f (0,A.t₀,pt x)) :
    Regular (A.partialAt d f) := by
  intro x
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) (A.atGraph (wall x)) := by
    rw [A.atGraph_wall]
    exact (hf x).fderiv_right (by simp)
  exact (h.comp (wall x) (A.atGraph_smooth x)).clm_apply contDiffAt_const

lemma cylinder_diff (A : Data) {f : Cyl → ℝ}
    (hf : ∀ x : Sph, ContDiffAt ℝ ∞ f (0,A.t₀,pt x)) :
    ∀ᶠ p in collar, DifferentiableAt ℝ f (A.atGraph p) := by
  refine collar_of_near fun x => ?_
  have h : ContDiffAt ℝ 1 f (A.atGraph (wall x)) := by
    rw [A.atGraph_wall]
    exact (hf x).of_le (by simp)
  exact ((A.atGraph_smooth x).continuousAt.eventually (h.eventually (by simp))).mono
    fun _ hp => hp.differentiableAt one_ne_zero

lemma gtt_regular (A : Data) (x : Sph) :
    ContDiffAt ℝ ∞ A.gtt (0,A.t₀,pt x) :=
  (by unfold plus; fun_prop :
    ContDiffAt ℝ ∞ (fun c : Cyl => -(plus c.1)^2) (0,A.t₀,pt x)).add
    ((contDiffAt_fst.pow _).mul (A.tt_smooth x))

lemma gta_regular (A : Data) (i : J) (x : Sph) :
    ContDiffAt ℝ ∞ (fun c => A.gta c i) (0,A.t₀,pt x) :=
  (contDiffAt_fst.pow _).mul (A.ta_smooth i x)

lemma gaa_regular (A : Data) (i j : J) (x : Sph) :
    ContDiffAt ℝ ∞ (fun c => A.gaa c i j) (0,A.t₀,pt x) :=
  (by unfold minus; fun_prop :
    ContDiffAt ℝ ∞ (fun c : Cyl => (minus c.1)^2 * (1:Mat) i j) (0,A.t₀,pt x)).add
    ((contDiffAt_fst.pow _).mul (A.aa_smooth i j x))

lemma partial_cubic (A : Data) (d : Cyl) {f : Cyl → ℝ}
    (hf : ∀ x : Sph, ContDiffAt ℝ ∞ f (0,A.t₀,pt x)) :
    ∀ᶠ p in collar, A.partialAt d (fun c => c.1^3 * f c) p =
      3 * p.1 ^ 2 * d.1 * f (A.atGraph p) + p.1 ^ 3 * A.partialAt d f p := by
  filter_upwards [A.cylinder_diff hf] with p hp
  let c := A.atGraph p
  have hd : HasDerivAt (fun t : ℝ => c + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add c
  have h0 : c + (0:ℝ) • d = c := by simp
  have hh : HasDerivAt (fun t : ℝ => f (c + t • d)) (A.partialAt d f p) 0 := by
    have h' : DifferentiableAt ℝ f (c + (0:ℝ) • d) := h0.symm ▸ hp
    have h'' := h'.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [h0] at h''
    exact h''
  have hz : HasDerivAt (fun t : ℝ => (c + t • d).1) d.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d.1).const_add c.1
  have h := (hz.pow 3).mul hh
  have h' : DifferentiableAt ℝ (fun b : Cyl => b.1^3 * f b) (c + (0:ℝ) • d) := by
    rw [h0]
    exact (differentiableAt_fst.pow 3).mul hp
  have h'' := h'.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h0] at h''
  have he := h''.unique h
  simp only [Pi.pow_apply, h0, Nat.cast_ofNat, Nat.reduceSub] at he
  exact he

lemma partial_gaa (A : Data) (d : Cyl) (i j : J) :
    ∀ᶠ p in collar, A.partialAt d (fun c => A.gaa c i j) p =
      -(p.1 * minus p.1 * d.1) * (1 : Mat) i j +
        (3 * p.1 ^ 2 * d.1 * A.aa (A.atGraph p) i j +
          p.1 ^ 3 * A.partialAt d (fun c => A.aa c i j) p) := by
  filter_upwards [A.partial_cubic d (A.aa_smooth i j), A.cylinder_diff (A.aa_smooth i j)]
    with p he hp
  rw [← he]
  let f := fun c : Cyl => (minus c.1)^2 * (1:Mat) i j
  let g := fun c : Cyl => c.1^3 * A.aa c i j
  have hf : DifferentiableAt ℝ f (A.atGraph p) := by unfold f minus; fun_prop
  have hg : DifferentiableAt ℝ g (A.atGraph p) := (differentiableAt_fst.pow 3).mul hp
  have ha : A.partialAt d (fun c => A.gaa c i j) p = A.partialAt d f p + A.partialAt d g p :=
    congrArg (fun L : Cyl →L[ℝ] ℝ => L d) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [ha]
  refine congrArg (fun r => r + A.partialAt d g p) ?_
  have ht : HasDerivAt (fun t : ℝ => f (A.atGraph p + t • d)) (A.partialAt d f p) 0 :=
    hf.hasFDerivAt.hasLineDerivAt d
  have hz : HasDerivAt (fun t : ℝ => (A.atGraph p + t • d).1) d.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d.1).const_add (A.atGraph p).1
  have hm := (((((hz.pow 2).div_const 4).const_sub 1).pow 2).mul_const ((1:Mat) i j))
  refine (ht.unique hm).trans ?_
  simp only [Pi.pow_apply,zero_smul,add_zero,atGraph,minus]
  push_cast
  ring

lemma partial_gaa_z (A : Data) (i j : J) :
    Agree 3 (A.partialAt radialDir (fun c => A.gaa c i j))
      (fun p => -p.1 * (1 : Mat) i j + 3 * p.1 ^ 2 * A.H p i j) := by
  have hf := A.on_graph_regular (A.aa_smooth i j)
  have h := Flat.of_vanish (hf.sub (A.smooth_H i j)) (by
    intro x
    rw [A.atGraph_wall,sub_eq_zero]; rfl)
  have hd := A.regular_partial radialDir (A.gaa_regular i j)
  have hg := (Regular.z.neg.mul (Regular.const ((1:Mat) i j))).add
    (((Regular.const 3).mul (Regular.z.pow 2)).mul (A.smooth_H i j))
  have h₁ := (Flat.zpow 3).mul_right ((Regular.const ((1:Mat) i j)).div_const 4)
  have h₂ := (((Flat.zpow 2).mul h).mul_left (Regular.const 3))
  have h₃ := (Flat.zpow 3).mul_right (A.regular_partial radialDir (A.aa_smooth i j))
  refine ⟨hd,hg,((h₁.add h₂).add h₃).congr (hd.sub hg) ?_⟩
  filter_upwards [A.partial_gaa radialDir i j] with p hp
  rw [hp]
  simp only [radialDir,minus]
  ring

lemma partial_gaa_t (A : Data) (i j : J) :
    Flat 3 (A.partialAt timeDir (fun c => A.gaa c i j)) := by
  refine ((Flat.zpow 3).mul_right (A.regular_partial timeDir (A.aa_smooth i j))).congr
    (A.regular_partial timeDir (A.gaa_regular i j)) ?_
  filter_upwards [A.partial_gaa timeDir i j] with p hp
  rw [hp]
  simp [timeDir]

lemma partial_gta_z (A : Data) (i : J) :
    Flat 2 (A.partialAt radialDir (fun c => A.gta c i)) := by
  have h₁ := ((Flat.zpow 2).mul_left (Regular.const 3)).mul_right
    (A.on_graph_regular (A.ta_smooth i))
  have h₂ := (Flat.zpow 3).mul_right (A.regular_partial radialDir (A.ta_smooth i))
  refine (h₁.add (h₂.lower (by decide))).congr (A.regular_partial radialDir (A.gta_regular i)) ?_
  filter_upwards [A.partial_cubic radialDir (A.ta_smooth i)] with p hp
  simp only [radialDir,mul_one] at hp
  exact hp.symm

end Data

end NullPenrose.Uniformization.FG
end
