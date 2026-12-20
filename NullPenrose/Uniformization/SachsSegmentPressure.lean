module

public import NullPenrose.Uniformization.SachsSegmentNormals

/-!
# Incoming expansion in the normalized sky

The derivative of the boost in the differentiated normal vanishes in
the tangential contraction by orthogonality.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

namespace Represents

variable (hr : a < r) {F : V3 → V3} {ρ : Sph → ℝ} {d : ℝ}
    (U : X.AlignedCut p d r ρ F) (G : SkyInverse F)
local notation "S" => H.sky h hr U G

variable {y u v : V3}

lemma tangent_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A B : V3 → Y}
    (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) (hab : ∀ z : V3, z ∈ S2 → A z = B z)
    (ha : DifferentiableAt ℝ A y) (hb : DifferentiableAt ℝ B y) :
    fderiv ℝ A y u = fderiv ℝ B y u := by
  obtain ⟨x,rfl⟩ := point_of_unit hy
  exact Rest.tangent_congr (fun w => hab _ (pt_dot_self w)) ha hb hu

lemma normal_rate (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) :
    D.M.g (L.point r (G.val y)) (fderiv ℝ (S).normal y u) ((S).V y u) =
      ((S).R y / r) * D.M.g (L.point r (G.val y))
        (fderiv ℝ (L.N r) (G.val y) (fderiv ℝ G.val y u)) ((S).V y u) := by
  let factor := fun z => (S).R z / r
  have hd : DifferentiableAt ℝ factor y := ((S).R_C5.div_const r).differentiable (by norm_num) y
  have hn := (L.normal r hr).differentiable one_ne_zero (G.val y)
  have hg := G.smooth.differentiable (by norm_num) y
  have he := tangent_congr (A := (S).normal) (B := fun z => factor z • ((L.N r) ∘ G.val) z)
    hy hu (fun _ hz => H.normal h hr U G hz)
    ((S).normal_C1.differentiable one_ne_zero y) (hd.smul (hn.comp _ hg))
  rw [fderiv_fun_smul hd (hn.comp _ hg),fderiv_comp _ hn hg,add_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,ContinuousLinearMap.comp_apply,
    Function.comp_apply] at he
  rw [he,map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,
    H.orthogonal h hr U G hy hu,smul_zero]
  simp only [add_zero,smul_eq_mul,factor]

lemma second_form (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) :
    (S).secondForm (S).normal y u =
      ((S).R y / r) * L.incoming r (G.val y) (fderiv ℝ G.val y u) := by
  change D.M.g (L.point r (G.val y)) (fderiv ℝ (S).normal y u) ((S).V y u) +
    D.M.K (L.point r (G.val y)) ((S).V y u) ((S).normal y) ((S).V y u) = _
  rw [H.normal_rate h hr U G hy hu,H.normal h hr U G hy,Tetrad.k_smul',
    H.vector h hr U G hu,incoming,mul_add]

lemma incoming_homogeneous (L : D.Foliation a) (r : ℝ) (x u : V3) (c : ℝ) :
    L.incoming r x (c • u) = c ^ 2 * L.incoming r x u := by
  have hv : L.lift r x (c • u) = c • L.lift r x u := by simp [lift]
  have hk : D.M.K (L.point r x) (L.lift r x u) (L.N r x) (c • L.lift r x u) =
      c • D.M.K (L.point r x) (L.lift r x u) (L.N r x) (L.lift r x u) :=
    map_smul (D.M.lowerForm _ _ _) c _
  rw [incoming,hv,Tetrad.k_smul,hk,map_smul,map_smul,map_smul,smul_apply,incoming]
  simp only [smul_eq_mul]
  ring

lemma incoming_trace {x : Sph} (hx : G.val y = pt x) (f : Frame u v y) :
    L.incoming r (G.val y) (fderiv ℝ G.val y u) + L.incoming r (G.val y) (fderiv ℝ G.val y v) =
      (S).R y ^ 2 * X.pressure.atPoint r x := by
  let c := ((S).R y)⁻¹
  let A (z : V3) := c • fderiv ℝ G.val y z
  have ht (z : V3) (hz : z ⬝ᵥ y = 0) : A z ⬝ᵥ G.val y = 0 := by
    rw [smul_dotProduct,G.tangent f.hxx hz,smul_zero]
  have hp (z w : V3) (hz : z ⬝ᵥ y = 0) (hw : w ⬝ᵥ y = 0) :
      D.M.g (L.point r (G.val y)) (horizontal (A z)) (horizontal (A w)) = z ⬝ᵥ w := by
    rw [horizontal_smul,horizontal_smul,map_smul,map_smul,smul_apply]
    change c * (c * L.q r (G.val y) _ _) = _
    rw [H.pair h hr U G f.hxx hz hw]
    dsimp only [c]
    field_simp [((S).R_pos y).ne']
  have hg : D.M.ScreenPair (L.point r (G.val y)) (A u) (A v) :=
    ⟨ht u f.hux,ht v f.hvx,(hp _ _ f.hux f.hux).trans f.hu,
      (hp _ _ f.hux f.hvx).trans f.huv,(hp _ _ f.hvx f.hvx).trans f.hv⟩
  rw [hx] at hg
  have he := H.pressure r hr x _ _ hg
  rw [← hx] at he
  dsimp only [A,c] at he
  rw [incoming_homogeneous,incoming_homogeneous,← mul_add,inv_pow] at he
  rw [← he,mul_inv_cancel_left₀ (sq_pos_of_pos ((S).R_pos y)).ne']

lemma pressure_at (x : Sph) (θ φ : ℝ) (he : F (pt x) = nVec θ φ) :
    (S).expansion (S).normal θ φ = ρ x * X.pressure.atPoint r x := by
  have hx : G.val (nVec θ φ) = pt x := he ▸ G.left (pt_dot_self x)
  have f := frameS θ φ
  dsimp only [Affine.Sky.expansion]
  rw [H.second_form h hr U G f.hxx f.hux,H.second_form h hr U G f.hxx f.hvx,
    ← mul_add,H.incoming_trace h hr U G hx f,H.radius h hr U G f.hxx hx]
  field_simp [(h.positive.trans hr).ne',(U.positive x).ne']

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
