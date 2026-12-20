module

public import NullPenrose.Uniformization.SobolevGraph

/-!
# The Banach algebra of first-order Sobolev functions on the sky

Use the uniform norm of the continuous representative plus the
largest of the three `Lᵖ` norms of the weak rotation derivatives.
Completeness follows from the actual closed derivative graph.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

variable (p : Index)

def algebra : Subalgebra ℝ SF where
  carrier := {f | ∃ u, Graph p f u}
  add_mem' := by
    rintro f g ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨_, hu.add hv⟩
  mul_mem' := by
    rintro f g ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨_, hu.mul hv⟩
  algebraMap_mem' := fun c => ⟨_, graph_const p c⟩

/-- The completed space, with unique continuous representative. -/
def W1 := ↥(algebra p)

namespace W1

instance : CommRing (W1 p) := inferInstanceAs (CommRing ↥(algebra p))
instance : Algebra ℝ (W1 p) := inferInstanceAs (Algebra ℝ ↥(algebra p))

variable {p}

def sf (f : W1 p) : SF := (show ↥(algebra p) from f).val

instance : CoeFun (W1 p) (fun _ => Sph → ℝ) := ⟨fun f => f.sf⟩

lemma mem (f : W1 p) : ∃ u, Graph p f.sf u := (show ↥(algebra p) from f).property

def D (f : W1 p) : Derivatives p := f.mem.choose

lemma graph (f : W1 p) : Graph p f.sf f.D := f.mem.choose_spec

def ofGraph {f : SF} {u : Derivatives p} (h : Graph p f u) : W1 p :=
  (⟨f, u, h⟩ : ↥(algebra p))

@[simp] lemma ofGraph_sf {f : SF} {u : Derivatives p} (h : Graph p f u) : (ofGraph h).sf = f := rfl
@[simp] lemma ofGraph_D {f : SF} {u : Derivatives p} (h : Graph p f u) : (ofGraph h).D = u :=
  (ofGraph h).graph.unique h

@[ext] lemma ext {f g : W1 p} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

@[simp] lemma zero_sf : (0 : W1 p).sf = 0 := rfl
@[simp] lemma one_sf : (1 : W1 p).sf = 1 := rfl
@[simp] lemma add_sf (f g : W1 p) : (f + g).sf = f.sf + g.sf := rfl
@[simp] lemma sub_sf (f g : W1 p) : (f - g).sf = f.sf - g.sf := rfl
@[simp] lemma mul_sf (f g : W1 p) : (f * g).sf = f.sf * g.sf := rfl
@[simp] lemma smul_sf (r : ℝ) (f : W1 p) : (r • f).sf = r • f.sf := rfl

@[simp] lemma D_zero : (0 : W1 p).D = 0 := graph _ |>.unique (graph_const p 0)
@[simp] lemma D_one : (1 : W1 p).D = 0 := graph _ |>.unique (graph_const p 1)
lemma D_add (f g : W1 p) : (f + g).D = f.D + g.D := (f + g).graph.unique (f.graph.add g.graph)
lemma D_sub (f g : W1 p) : (f - g).D = f.D - g.D := (f - g).graph.unique (f.graph.sub g.graph)
lemma D_smul (c : ℝ) (f : W1 p) : (c • f).D = c • f.D := (c • f).graph.unique (f.graph.smul c)
lemma D_mul (f g : W1 p) : (f * g).D = productD p f.sf g.sf f.D g.D :=
  (f * g).graph.unique (f.graph.mul g.graph)

instance : Norm (W1 p) := ⟨fun f => ‖f.sf‖ + ‖f.D‖⟩

lemma norm_def (f : W1 p) : ‖f‖ = ‖f.sf‖ + ‖f.D‖ := rfl
lemma sf_le (f : W1 p) : ‖f.sf‖ ≤ ‖f‖ := le_add_of_nonneg_right (norm_nonneg _)
lemma D_le (f : W1 p) : ‖f.D‖ ≤ ‖f‖ := le_add_of_nonneg_left (norm_nonneg _)

theorem normCore : NormedSpace.Core ℝ (W1 p) where
  norm_nonneg f := add_nonneg (norm_nonneg _) (norm_nonneg _)
  norm_smul r f := by
    rw [norm_def, norm_def, smul_sf, D_smul, norm_smul, norm_smul, mul_add]
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def, add_sf, D_add]
    linarith [norm_add_le f.sf g.sf, norm_add_le f.D g.D]
  norm_eq_zero_iff f := by
    constructor
    · intro h
      exact Subtype.ext (norm_le_zero_iff.mp (f.sf_le.trans h.le))
    · rintro rfl
      rw [norm_def, zero_sf, D_zero, norm_zero, norm_zero, add_zero]

instance : NormedAddCommGroup (W1 p) := NormedAddCommGroup.ofCore normCore

instance : NormedCommRing (W1 p) where
  __ : NormedAddCommGroup (W1 p) := inferInstance
  __ : CommRing (W1 p) := inferInstance
  norm_mul_le f g := by
    rw [norm_def, norm_def, norm_def, mul_sf, D_mul]
    nlinarith [norm_mul_le f.sf g.sf, productD_norm p f.sf g.sf f.D g.D,
      mul_nonneg (norm_nonneg f.D) (norm_nonneg g.D)]

instance : NormedAlgebra ℝ (W1 p) where
  __ : Algebra ℝ (W1 p) := inferInstance
  norm_smul_le r f := (normCore.norm_smul r f).le

def forget : W1 p →L[ℝ] SF :=
  LinearMap.mkContinuous
    ({ toFun := sf, map_add' := add_sf, map_smul' := smul_sf } : W1 p →ₗ[ℝ] SF)
    1 (fun f => by rw [one_mul]; exact f.sf_le)

def derivative : W1 p →L[ℝ] Derivatives p :=
  LinearMap.mkContinuous
    ({ toFun := D, map_add' := D_add, map_smul' := D_smul } : W1 p →ₗ[ℝ] Derivatives p)
    1 (fun f => by rw [one_mul]; exact f.D_le)

instance : CompleteSpace (W1 p) := Metric.complete_of_cauchySeq_tendsto fun u hu => by
  have hs : CauchySeq (fun n => (u n).sf) := forget.uniformContinuous.comp_cauchySeq hu
  have hd : CauchySeq (fun n => (u n).D) := derivative.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hs
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hd
  have he : Graph p g v := (graph_closed p).mem_of_tendsto (hg.prodMk_nhds hv)
    (.of_forall fun n => (u n).graph)
  refine ⟨ofGraph he, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg hv ⊢
  simp_rw [norm_def, sub_sf, D_sub, ofGraph_sf, ofGraph_D]
  simpa only [add_zero] using hg.add hv

def embed : W1 p →A[ℝ] SF where
  toFun := sf
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := forget.continuous

lemma holder (f : W1 p) : HasPower (alpha p) f.sf :=
  ⟨_, mul_nonneg (morreyCost_pos p).le (norm_nonneg _), f.graph.holder⟩

end W1

end

end NullPenrose.Uniformization.Sobolev
