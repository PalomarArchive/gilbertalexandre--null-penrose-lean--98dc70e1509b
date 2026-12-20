module

public import NullPenrose.Uniformization.FGTrace

/-!
# Normal fields of an arriving null graph

The timelike field is built from the inverse angular metric and graph
gradient. The eikonal equation normalizes the physical frame. The outgoing
sum agrees with the differential of the graph in the generator direction.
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
namespace Data
variable {A : Data}

/-- Cylinder vectors expressed in the graph frame. -/
def frame (A : Data) (p : X) (r : ℝ) (v : V3) : Cyl :=
  (0,r + A.tilt p ⬝ᵥ v,v)

def E (A : Data) (p : X) (v : V3) : Cyl := A.frame p 0 v

lemma frame_metric (A : Data) (p : X) (r s : ℝ) (v w : V3) :
    A.metric (A.atGraph p) (A.frame p r v) (A.frame p s w) =
      A.gtt (A.atGraph p) * r * s + r * (A.mixed p ⬝ᵥ w) +
      s * (A.mixed p ⬝ᵥ v) + v ⬝ᵥ A.Q p *ᵥ w := by
  simp only [frame, metric, mixed, Q, Matrix.add_mulVec, Matrix.smul_mulVec,
    outer_apply, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v (A.tilt p), dotProduct_comm v (A.gta (A.atGraph p))]
  ring

/-- Compact timelike normal, oriented so the outgoing generator points
toward decreasing z. The physical unit normal is z/L times this field. -/
def timelike (A : Data) (p : X) : Cyl :=
  A.frame p (-(dz A.φ p)) (dz A.φ p • A.shift p)

def outside : Cyl := (-1,0,0)

lemma outward_generator (A : Data) (p : X) :
    A.timelike p + outside = -A.liftGraph p (1,A.velocity p) := by
  simp only [timelike,frame,outside,liftGraph,velocity, Prod.mk_add_mk,
    Prod.neg_mk,zero_add,add_zero,neg_smul,dotProduct_neg,mul_one,neg_neg]
  simp [add_comm]

lemma frame_normal (A : Data) :
    ∀ᶠ p in collar, ∀ r v, A.metric (A.atGraph p) (A.frame p r v) (A.timelike p) =
      dz A.φ p * r * A.lapseSq p := by
  filter_upwards [A.shift_eq] with p hp
  intro r v
  rw [timelike,frame_metric,Matrix.mulVec_smul,hp,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,dotProduct_comm v]
  unfold lapseSq
  ring

theorem orthonormal (hn : A.IsNull) :
    ∀ᶠ p in collar,
      p.2 ⬝ᵥ (A.timelike p).2.2 = 0 ∧
      A.metric (A.atGraph p) (A.timelike p) (A.timelike p) = -1 ∧
      A.metric (A.atGraph p) outside outside = 1 ∧
      A.metric (A.atGraph p) (A.timelike p) outside = 0 ∧
      ∀ v, A.metric (A.atGraph p) (A.E p v) (A.timelike p) = 0 ∧
        A.metric (A.atGraph p) (A.E p v) outside = 0 := by
  filter_upwards [A.frame_normal, A.shift_tangent,eikonal_zero hn] with p h ht he
  have h0 (r : ℝ) (v : V3) : A.metric (A.atGraph p) (A.frame p r v) outside = 0 := by
    simp [metric,frame,outside]
  refine ⟨?_,?_,by simp [metric,outside],h0 _ _,fun v => ⟨?_,h0 _ _⟩⟩
  · simp [timelike,frame,dotProduct_smul,ht]
  · change A.metric _ (A.frame p _ _) _ = _
    rw [h]
    unfold eikonal at he
    linear_combination -he
  · rw [E,h,mul_zero,zero_mul]

/-- Physical normals. -/
def U (A : Data) (p : X) := (p.1 / A.L) • A.timelike p
def N (A : Data) (p : X) := (p.1 / A.L) • outside
def ell (A : Data) (p : X) := A.U p + A.N p
def inward (A : Data) (p : X) := (1/2 : ℝ) • (A.U p - A.N p)

lemma to_physical (A : Data) (p : X) (hz : 0 < p.1) (u v : Cyl) :
    A.physical (A.atGraph p) ((p.1/A.L) • u) ((p.1/A.L) • v) = A.metric (A.atGraph p) u v := by
  have hL := A.length
  rw [physical,show (A.atGraph p).1 = p.1 from rfl]
  simp only [metric, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,dotProduct_smul,
    Matrix.mulVec_smul,smul_dotProduct]
  field_simp

lemma physical_frame (hn : A.IsNull) :
    ∀ᶠ p in collar, A.physical (A.atGraph p) (A.U p) (A.U p) = -1 ∧
      A.physical (A.atGraph p) (A.N p) (A.N p) = 1 ∧
      A.physical (A.atGraph p) (A.U p) (A.N p) = 0 := by
  filter_upwards [orthonormal hn,collar_pos] with p h hp
  rw [U,N,A.to_physical p hp,A.to_physical p hp,A.to_physical p hp]
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

lemma physical_left (A : Data) (c u v w : Cyl) :
    A.physical c (u + v) w = A.physical c u w + A.physical c v w := by
  simp only [physical, metric, Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]
  ring

lemma physical_right (A : Data) (c u v w : Cyl) :
    A.physical c u (v + w) = A.physical c u v + A.physical c u w := by
  simp only [physical, metric, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, dotProduct_add]
  ring

lemma physical_scale (A : Data) (c u v : Cyl) (s : ℝ) :
    A.physical c u (s • v) = s * A.physical c u v := by
  simp only [physical, metric, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]
  ring

lemma physical_scale_left (A : Data) (c u v : Cyl) (s : ℝ) :
    A.physical c (s • u) v = s * A.physical c u v := by
  simp only [physical, metric, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

lemma physical_diff (A : Data) (c u v w : Cyl) :
    A.physical c u (v - w) = A.physical c u v - A.physical c u w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w, physical_right, physical_scale]
  ring

lemma physical_diff_left (A : Data) (c u v w : Cyl) :
    A.physical c (u - v) w = A.physical c u w - A.physical c v w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, physical_left, physical_scale_left]
  ring

/-- Normalized physical null pair with outgoing generator tangent to the sheet. -/
theorem null_frame (hn : A.IsNull) :
    ∀ᶠ p in collar,
      A.ell p = -(p.1 / A.L) • (fderiv ℝ A.atGraph p (1,A.velocity p)) ∧
      A.physical (A.atGraph p) (A.ell p) (A.ell p) = 0 ∧
      A.physical (A.atGraph p) (A.inward p) (A.inward p) = 0 ∧
      A.physical (A.atGraph p) (A.ell p) (A.inward p) = -1 ∧
      ∀ v, A.physical (A.atGraph p) (A.E p v) (A.ell p) = 0 ∧
        A.physical (A.atGraph p) (A.E p v) (A.inward p) = 0 := by
  filter_upwards [physical_frame hn, orthonormal hn, A.graph.differentiable,
    A.shift_tangent] with p hp h hd hs
  obtain ⟨hU,hN,hUN⟩ := hp
  have hNU : A.physical (A.atGraph p) (A.N p) (A.U p) = 0 := by
    simp [N,U,physical,metric,outside,timelike,frame]
  have hv : p.2 ⬝ᵥ (A.velocity p) = 0 := by simp [velocity,dotProduct_smul,hs]
  refine ⟨?_,?_,?_,?_,fun v => ?_⟩
  · rw [ell,U,N, ← smul_add, A.outward_generator, A.liftGraph_eq_fderiv hd
      (show p.2 ⬝ᵥ ((1,A.velocity p) : X).2 = 0 from hv), smul_neg, neg_smul]
  · rw [ell, physical_left, physical_right, physical_right,hU,hN,hUN,hNU]
    norm_num
  · rw [inward, physical_scale, physical_scale_left, physical_diff_left, physical_diff,
      physical_diff, hU,hN,hUN,hNU]
    norm_num
  · rw [inward,ell, physical_scale, physical_diff, physical_left,
      physical_left, hU,hN,hUN,hNU]
    norm_num
  · obtain ⟨hu,hn'⟩ := h.2.2.2.2 v
    simp only [ell,inward,physical_right,physical_scale,physical_diff,U,N]
    simp [physical,hu,hn']

end Data

end NullPenrose.Uniformization.FG
end
