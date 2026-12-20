module

public import NullPenrose.ShearedComplete.FitHolder

/-!
# All-order gain for the Green operator with preserved Hölder exponent
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential

namespace RN


namespace AngularRegularity

open NullPenrose.Potential.Schauder NullPenrose.SphereGreenOperator


variable {F : Fit.E3 → ℝ} {n : ℕ}

lemma green_first {f : SF} (hf : IsHolder f) : Regular 1 (greenE f) := by
  obtain ⟨H,hH,hh⟩ := hf
  have hc := contDiffOn_greenE hh hH
  have hp : Half 0 (greenE f) := by
    change IsHolder (fun x : Sph => greenE f x)
    simp only [greenE_sph]
    exact isHolder_greenOp f
  refine ⟨hc,show Half 0 (greenE f) ∧ Half 0 (fderiv ℝ (greenE f)) from ⟨hp,?_⟩⟩
  change IsHolder (fun x : Sph => fderiv ℝ (greenE f) x)
  have hd (x : Sph) : fderiv ℝ (greenE f) x = greenE' f x :=
    (hasFDerivAt_greenE hh hH (sph_ne_zero x)).1.fderiv
  simp_rw [hd]
  exact isHolder_greenE' hh hH


def rotate (F : Fit.E3 → ℝ) (i : Fin 3) (x : Fit.E3) :=
  fderiv ℝ F x (Om i x)

lemma rotate_smooth (h : ContDiff ℝ (n+1:ℕ) F) (i : Fin 3) :
    ContDiff ℝ n (rotate F i) :=
  (h.fderiv_right (by simp)).clm_apply (Om i).contDiff

lemma rotate_regular (h : Regular (n+1) F) (i : Fin 3) :
    Regular n (rotate F i) :=
  h.derivative.binary (Regular.of_smooth (Om i).contDiff)
    (φ := fun p : (Fit.E3 →L[ℝ] ℝ) × Fit.E3 => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd)

def coefficient (i : Fin 3) (x : Fit.E3) : Fit.E3 →L[ℝ] ℝ :=
  (‖x‖ ^ 2)⁻¹ • innerSL ℝ (Om i x)

lemma coefficient_regular (i : Fin 3) : Regular n (coefficient i) :=
  Regular.of_region (((contDiff_norm_sq ℝ).contDiffOn.inv fun _ hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hx)).smul
      (((innerSL ℝ).comp (Om i)).contDiff.contDiffOn))


lemma green_gain (h : ContDiff ℝ n F) (hf : Regular n F) :
    Regular (n+1) (greenE (traceE F h.continuous)) := by
  induction n generalizing F with
  | zero => exact green_first hf.jets
  | succ n ih =>
    have h1 : ContDiff ℝ 1 F := h.of_le (by simp)
    let f := traceE F h.continuous
    have hg : Regular (n+1) (greenE f) := ih (h.of_le (by simp)) hf.reduce
    have hd (x) (hx : x ∈ Region) := hg.diff hx
    let ψ (i : Fin 3) (x : Fit.E3) := Om i (greenE f x) + greenE (dTrace (rotFam i) F h1) x
    have hp (i) : Regular (n+1) (ψ i) :=
      (hg.compose (Om i).contDiff).add (ih (rotate_smooth h i) (rotate_regular hf i))
    let K (i : Fin 3) (x : Fit.E3) := (coefficient i x).smulRight (ψ i x)
    have hk (i) : Regular (n+1) (K i) :=
      (coefficient_regular i).binary (hp i)
        (φ := fun p : (Fit.E3 →L[ℝ] ℝ) × Fit.E3 => p.1.smulRight p.2)
        (contDiff_fst.smulRight contDiff_snd)
    refine hg.step ((Regular.sum Finset.univ hk).congr fun x hx => ?_) hd
    rw [fderiv_greenE_eq hx (hd _ (sph_ne_zero _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : fderiv ℝ (greenE f) (radE x) (Om i (radE x)) = ψ i x :=
      fderiv_greenE_rot (rotFam i) h1 (radE x) (hd _ (sph_ne_zero _))
    rw [hr]
    rfl


lemma greenV_smooth {f : SF} (h : Regular n (greenE f)) :
    ContDiff ℝ n (greenV f) := by
  refine contDiff_of_contDiffOn_ne ?_ ?_
  · have hm : MapsTo (WithLp.toLp 2 : V3 → Fit.E3) {v | v ≠ 0} Region := fun v hv h0 =>
      hv (by simpa using h0)
    have hc : ContDiff ℝ n cutoff := by simpa using (contDiff_cutoff (k := n))
    exact hc.contDiffOn.smul
      (PiLp.contDiff_ofLp.comp_contDiffOn (h.smooth.comp PiLp.contDiff_toLp.contDiffOn hm))
  · have h : (0 : V3) ⬝ᵥ 0 < 1 / 4 := by simp
    filter_upwards [(contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_lt
      continuousAt_const h] with v hv
    rw [greenV,cutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]

lemma greenV_regular {f : SF} (h : Regular n (greenE f)) :
    Regular n (fun x : Fit.E3 => greenV f (WithLp.ofLp x)) := by
  have hc : ContDiff ℝ (n+1:ℕ) cutoff := by simpa using (contDiff_cutoff (k := n+1))
  exact (Regular.of_smooth (hc.comp PiLp.contDiff_ofLp)).binary
    (h.compose PiLp.contDiff_ofLp) (φ := fun p : ℝ × V3 => p.1 • p.2)
    (contDiff_fst.smul contDiff_snd)


def vector (f g : SF) (x : V3) := greenV f x + crossProduct x (greenV g x)

variable {f g : SF}

lemma vector_smooth (hf : Regular n (greenE f)) (hg : Regular n (greenE g)) :
    ContDiff ℝ n (vector f g) :=
  (greenV_smooth hf).add (crossBL.isBoundedBilinearMap.contDiff.comp
    (contDiff_id.prodMk (greenV_smooth hg)))

lemma vector_regular (hf : Regular n (greenE f)) (hg : Regular n (greenE g)) :
    Regular n (fun x : Fit.E3 => vector f g (WithLp.ofLp x)) :=
  (greenV_regular hf).add ((Regular.of_smooth PiLp.contDiff_ofLp).binary
    (greenV_regular hg) crossBL.isBoundedBilinearMap.contDiff)

lemma vector_tangent (f g : SF) {x : V3} (hx : x ⬝ᵥ x = 1) :
    vector f g x ⬝ᵥ x = 0 := by
  rw [vector,add_dotProduct,greenV_tangent f x hx,cross_self_dot,add_zero]


lemma vector_equations (hf : Regular 2 (greenE f)) (hg : Regular 2 (greenE g))
    (a b : ℝ) :
    divS (vector f g) a b = f (skyPt (a,b)) - avg f ∧
    curlS (vector f g) a b = g (skyPt (a,b)) - avg g := by
  have hf1 : ContDiff ℝ 1 (greenV f) := (greenV_smooth hf).of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 (greenV g) := (greenV_smooth hg).of_le (by norm_num)
  unfold vector
  constructor
  · rw [divS_add hf1 (contDiff_cross_field hg1),
      divS_eq_of_trace_greenOp hf1 (greenV_tangent f) (greenV_trace f),
      divS_cross_field hg1,curlS_eq_of_trace_greenOp hg1 (greenV_tangent g) (greenV_trace g),
      neg_zero,add_zero]
  · rw [curlS_add hf1 (contDiff_cross_field hg1),
      curlS_eq_of_trace_greenOp hf1 (greenV_tangent f) (greenV_trace f),curlS_cross_field hg1,
      divS_eq_of_trace_greenOp hg1 (greenV_tangent g) (greenV_trace g),
      greenV_tangent g _ (nVec_dot_self a b),mul_zero,sub_zero,zero_add]

end AngularRegularity

end RN


end

end NullPenrose.ShearedFit
