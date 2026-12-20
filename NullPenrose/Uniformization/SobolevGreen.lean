module

public import NullPenrose.Uniformization.SobolevSpace
public import NullPenrose.Uniformization.CKAverage

/-!
# Sobolev control of scalar Green fields

On smooth inputs the supremum estimate uses the ordinary kernel.
Each derivative splits into a rotation of the output and the
singular integral estimated in `CZGreen`. Thus a Cauchy sequence
in `Lᵖ` has Green components Cauchy in the first-order graph norm.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon

local notation "Lin" => Fit.E3 →L[ℝ] ℝ

def component (L : Lin) (G : Fld) : SF := ⟨fun x => L (G x), L.continuous.comp G.continuous⟩

lemma component_apply (L : Lin) (G : Fld) (x : Sph) : component L G x = L (G x) := rfl

def Smooth.potential (F : Smooth) (L : Lin) : Smooth where
  val v := L (CK.lift (greenExt F.sf v))
  smooth := L.contDiff.comp (CK.lift.contDiff.comp (contDiff_greenExt F.val F.smooth))

lemma Smooth.potential_sf (F : Smooth) (L : Lin) :
    (F.potential L).sf = component L (greenOp F.sf) := by
  ext x
  change L (CK.lift (greenExt F.sf (pt x))) = L (greenOp F.sf x)
  rw [greenExt_pt]
  rfl

def spin (i : Fin 3) (G : Fld) : Fld := ⟨fun x => Om i (G x),
  (Om i).continuous.comp G.continuous⟩

lemma spin_norm (i : Fin 3) (G : Fld) : ‖spin i G‖ ≤ ‖G‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    (om_norm i _).trans (G.norm_coe_le_norm x)

lemma Smooth.potential_rot (F : Smooth) (L : Lin) (i : Fin 3) :
    angular (F.potential L).c1 i =
      component L (spin i (greenOp F.sf) + rise i F.c1) := by
  apply ContinuousMap.ext
  intro x
  change fderiv ℝ ((L.comp CK.lift) ∘ greenExt F.sf) (pt x) (axis i (pt x)) =
    L (Om i (greenOp F.sf x) + rise i F.c1 x)
  have hB : ContDiff ℝ 1 (greenExt F.sf) := contDiff_greenExt F.val (k := 1) F.c1
  rw [fderiv_comp _ _ (hB.differentiable one_ne_zero _), (L.comp CK.lift).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  · change L (CK.lift (fderiv ℝ (greenExt (trace F.val F.c1.continuous)) (pt x)
      (axis i (pt x)))) = _
    rw [rise_ext i F.c1, greenExt_pt, map_add]
    rfl
  · exact (L.comp CK.lift).differentiableAt

variable (p : Index)

lemma component_norm (L : Lin) (G : Fld) : ‖component L G‖ ≤ ‖L‖ * ‖G‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (G.norm_coe_le_norm x) (norm_nonneg _))

lemma component_lp (L : Lin) (G : Fld) :
    ‖includeC p (component L G)‖ ≤ ‖L‖ * ‖includeC p G‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [includeC_ae p (component L G), includeC_ae p G] with x hx hg
  rw [hx, hg]
  exact L.le_opNorm _

/-- A component of the Green field in the graph algebra. -/
def potential (L : Lin) (F : Smooth) : W1 p := W1.ofGraph (graph_smooth p (F.potential L))

lemma potential_sf (L : Lin) (F : Smooth) :
    (potential p L F).sf = component L (greenOp F.sf) := F.potential_sf L

lemma potential_apply (L : Lin) (F : Smooth) (x : Sph) :
    potential p L F x = L (greenOp F.sf x) := by
  rw [potential_sf, component_apply]

lemma potential_D (L : Lin) (F : Smooth) (i : Fin 3) :
    (potential p L F).D i =
      includeC p (component L (spin i (greenOp F.sf) + rise i F.c1)) := by
  rw [potential, W1.ofGraph_D, gradient, F.potential_rot]

theorem potential_bound (L : Lin) :
    ∃ C > 0, ∀ F : Smooth, ‖potential p L F‖ ≤ C * ‖includeC p F.sf‖ := by
  obtain ⟨K, hK, hk⟩ := rise_bounded p
  let B := fieldCost p ^ (1/q p)
  have hB : 0 < B := Real.rpow_pos_of_pos (fieldCost_pos _) _
  refine ⟨1 + ‖L‖ * (B + (B + K)), by positivity, fun F => ?_⟩
  have hG : ‖greenOp F.sf‖ ≤ B * ‖includeC p F.sf‖ := green_bound p _
  have hval : ‖(potential p L F).sf‖ ≤ ‖L‖ * (B * ‖includeC p F.sf‖) := by
    rw [potential_sf]
    exact (component_norm L _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
  have hder : ‖(potential p L F).D‖ ≤
      ‖L‖ * (B * ‖includeC p F.sf‖ + K * ‖includeC p F.sf‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [potential_D]
    refine (component_lp p L _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_includeC_le p _).trans ((spin_norm i _).trans hG)) (hk F.val F.c1 i))
  rw [W1.norm_def]
  linarith only [hval, hder, norm_nonneg (includeC p F.sf)]

def Smooth.minus (F G : Smooth) : Smooth := ⟨F.val - G.val, F.smooth.sub G.smooth⟩

lemma Smooth.minus_sf (F G : Smooth) : (F.minus G).sf = F.sf - G.sf := rfl

lemma potential_sub (L : Lin) (F G : Smooth) :
    potential p L (F.minus G) = potential p L F - potential p L G := by
  apply W1.ext
  intro x
  rw [W1.sub_sf, ContinuousMap.sub_apply, potential_apply, potential_apply, potential_apply,
    Smooth.minus_sf, map_sub, ContinuousMap.sub_apply, map_sub]

theorem potential_cauchy (L : Lin) {F : ℕ → Smooth}
    (hc : CauchySeq fun n => includeC p (F n).sf) :
    CauchySeq fun n => potential p L (F n) := by
  obtain ⟨K, hK, hb⟩ := potential_bound p L
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε/K) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, ← potential_sub]
  refine (hb _).trans_lt ?_
  rw [Smooth.minus_sf, map_sub, ← dist_eq_norm]
  exact (lt_div_iff₀' hK).mp (hN m hm n hn)

/-- Pointwise realization in the completed Sobolev space. -/
def Realized (f : Sph → ℝ) : Prop := ∃ g : W1 p, ∀ x, g x = f x

lemma realized_limits {F : ℕ → Smooth} (hc : CauchySeq fun n => includeC p (F n).sf)
    {u : Sph → Fit.E3} (ht : ∀ x, Tendsto (fun n => greenOp (F n).sf x) atTop (𝓝 (u x)))
    (L : Lin) : Realized p (fun x => L (u x)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (potential_cauchy p L hc)
  refine ⟨g, fun x => ?_⟩
  have h : Tendsto (fun n => potential p L (F n) x) atTop (𝓝 (g x)) :=
    (((ContinuousMap.evalCLM ℝ x).continuous.comp W1.forget.continuous).tendsto g).comp hg
  simp only [potential_apply] at h
  exact tendsto_nhds_unique h ((L.continuous.tendsto _).comp (ht x))

lemma green_realized (f : W1 p) (L : Lin) :
    Realized p (fun x => L (greenOp f.sf x)) := by
  obtain ⟨F, hF⟩ := f.graph.approximate
  have ht : Tendsto (fun n => (F n).sf) atTop (𝓝 f.sf) := hF.fst_nhds
  refine realized_limits p (F := F) (((includeC p).continuous.tendsto _).comp ht).cauchySeq
    (u := greenOp f.sf) (fun x => ?_) L
  exact (((ContinuousMap.evalCLM ℝ x).continuous.comp greenOp.continuous).tendsto _).comp ht

variable {p} {f g : Sph → ℝ}

lemma Realized.add (hf : Realized p f) (hg : Realized p g) :
    Realized p (fun x => f x + g x) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u+v, fun x => by rw [W1.add_sf, ContinuousMap.add_apply, hu, hv]⟩

lemma Realized.mul (hf : Realized p f) (hg : Realized p g) :
    Realized p (fun x => f x * g x) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u*v, fun x => by rw [W1.mul_sf, ContinuousMap.mul_apply, hu, hv]⟩

lemma Realized.sum (f : Fin 3 → Sph → ℝ) (hf : ∀ i, Realized p (f i)) :
    Realized p (fun x => ∑ i, f i x) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma Realized.coord (p : Index) (L : Lin) : Realized p (fun x => L x) :=
  ⟨W1.ofGraph (graph_smooth p ⟨L ∘ CK.lift, L.contDiff.comp CK.lift.contDiff⟩), fun _ => rfl⟩

end

end NullPenrose.Uniformization.Sobolev
