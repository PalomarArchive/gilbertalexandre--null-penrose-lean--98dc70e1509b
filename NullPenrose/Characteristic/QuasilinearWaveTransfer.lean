module

public import NullPenrose.Characteristic.QuasilinearWaveCompare

/-!
# Transformation of a wave jet on a chart intersection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Transverse Reduction

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Slice → Slice} {A : Slice → F →L[ℝ] F} {u : Slice → F} {q : Slice}

def transfer (T : Slice → Slice) (A : Slice → F →L[ℝ] F) (u : Slice → F) (q : Slice) :=
  A q (u (T q))

def transferFirst (T : Slice → Slice) (A : Slice → F →L[ℝ] F)
    (q : Slice) (y : F) (Y : Slice →L[ℝ] F) (i : Slot) :=
  A q (Y (first T q i)) + first A q i y

def transferLower (T : Slice → Slice) (A : Slice → F →L[ℝ] F)
    (q : Slice) (y : F) (Y : Slice →L[ℝ] F) (i j : Slot) :=
  A q (Y (second T q i j)) + first A q i (Y (first T q j)) +
    first A q j (Y (first T q i)) + second A q i j y

theorem transfer_first (hT : DifferentiableAt ℝ T q) (hA : DifferentiableAt ℝ A q)
    (hu : DifferentiableAt ℝ u (T q)) :
    first (transfer T A u) q = transferFirst T A q (u (T q)) (fderiv ℝ u (T q)) := by
  funext i
  unfold first transfer D
  erw [(hA.hasFDerivAt.clm_apply (hu.hasFDerivAt.comp _ hT.hasFDerivAt)).fderiv]
  rfl

private theorem diff_next {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Slice → E} (hf : ContDiffAt ℝ ∞ f q) (i : Slot) :
    DifferentiableAt ℝ (D (axis i) f) q :=
  ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)

private theorem near_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Slice → E} (hf : ContDiffAt ℝ ∞ f q) :
    ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ hy =>
    hy.differentiableAt one_ne_zero

theorem transfer_second (hT : ContDiffAt ℝ ∞ T q) (hA : ContDiffAt ℝ ∞ A q)
    (hu : ContDiffAt ℝ ∞ u (T q)) (i j : Slot) :
    second (transfer T A u) q i j =
      A q (fderiv ℝ (fderiv ℝ u) (T q) (first T q i) (first T q j)) +
        transferLower T A q (u (T q)) (fderiv ℝ u (T q)) i j := by
  have he : D (axis j) (transfer T A u) =ᶠ[𝓝 q]
      fun z => A z (fderiv ℝ u (T z) (D (axis j) T z)) + D (axis j) A z (u (T z)) := by
    filter_upwards [near_diff hT,near_diff hA,hT.continuousAt.eventually (near_diff hu)]
      with z ht ha hv
    exact congrFun (transfer_first ht ha hv) j
  have ht := (hT.differentiableAt (by simp)).hasFDerivAt
  have ha := (hA.differentiableAt (by simp)).hasFDerivAt
  have hv := (hu.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := ha.clm_apply ((hd.comp q ht).clm_apply (diff_next hT j).hasFDerivAt)
  have h₂ := (diff_next hA j).hasFDerivAt.clm_apply (hv.comp q ht)
  rw [second,D,he.fderiv_eq]
  erw [(h₁.fun_add h₂).fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,map_add,transferLower,first,second,D]
  abel

theorem slice_basis (v : Slice) : (∑ i, toChart v i • axis i) = v := by
  rw [Fin.sum_univ_four]
  ext i
  · simp [toChart,axis,eU,eV,angular]
  · simp [toChart,axis,eU,eV,angular]
  fin_cases i <;> simp [toChart,axis,eU,eV,angular,planeAxis]

theorem slice_expand (H : Slice →L[ℝ] Slice →L[ℝ] F) (v w : Slice) :
    H v w = ∑ i, ∑ j, (toChart v i * toChart w j) • H (axis i) (axis j) := by
  conv_lhs => rw [← slice_basis v,← slice_basis w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem slice_second (hu : ContDiffAt ℝ ∞ u q) (i j : Slot) :
    fderiv ℝ (fderiv ℝ u) q (axis i) (axis j) = second u q i j := by
  have h := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := (h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) q (𝕜 := ℝ))).fderiv
  unfold second D
  rw [hd]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]

def changeSymbol (T : Slice → Slice) (q : Slice) (M : Symbol) : Symbol :=
  fun a b => ∑ i, ∑ j, M i j * (toChart (first T q i) a * toChart (first T q j) b)

theorem change_contract (M : Symbol) (H : Slice →L[ℝ] Slice →L[ℝ] F) :
    contract M (fun i j => H (first T q i) (first T q j)) =
      contract (changeSymbol T q M) (fun a b => H (axis a) (axis b)) := by
  unfold contract changeSymbol
  simp only [slice_expand H (first T q _) (first T q _),Finset.smul_sum,Finset.sum_smul,smul_smul]
  let Z := fun i j a b => (M i j * (toChart (first T q i) a * toChart (first T q j) b)) •
    H (axis a) (axis b)
  change (∑ i, ∑ j, ∑ a, ∑ b, Z i j a b) = (∑ a, ∑ b, ∑ i, ∑ j, Z i j a b)
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ b, Z i j a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, Z i j a b := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [show ∀ i, (∑ j, ∑ b, Z i j a b) = (∑ b, ∑ j, Z i j a b) from
        fun _ => Finset.sum_comm]
      exact Finset.sum_comm

theorem transfer_contract (hT : ContDiffAt ℝ ∞ T q) (hA : ContDiffAt ℝ ∞ A q)
    (hu : ContDiffAt ℝ ∞ u (T q)) (M : Symbol) :
    contract M (second (transfer T A u) q) =
      A q (contract (changeSymbol T q M) (second u (T q))) +
        contract M (transferLower T A q (u (T q)) (fderiv ℝ u (T q))) := by
  have he := change_contract (T := T) (q := q) M (fderiv ℝ (fderiv ℝ u) (T q))
  simp only [slice_second hu] at he
  rw [← he]
  simp only [contract,transfer_second hT hA hu,smul_add,Finset.sum_add_distrib,map_sum,map_smul]

/-- The principal coefficients transform contravariantly. The source
has the additional first-jet terms from differentiating the chart
transition and the change of frame. -/
structure Compatible (P Q : Formula F) (T : Slice → Slice)
    (A : Slice → F →L[ℝ] F) (q : Slice) : Prop where
  base : ContDiffAt ℝ ∞ T q
  frame : ContDiffAt ℝ ∞ A q
  domain : ∀ y, (T q,y) ∈ Q.domain → (q,A q y) ∈ P.domain
  symbol : ∀ y, (T q,y) ∈ Q.domain →
    changeSymbol T q (P.metric (q,A q y)) = Q.metric (T q,y)
  source : ∀ y, (T q,y) ∈ Q.domain → ∀ Y : Slice →L[ℝ] F,
    P.source (q,A q y,transferFirst T A q y Y) =
      A q (Q.source (T q,y,fun i => Y (axis i))) +
        contract (P.metric (q,A q y)) (transferLower T A q y Y)

variable {P Q : Formula F} {E D' : Set Slice}

theorem Compatible.op (h : Compatible P Q T A q)
    (hu : ContDiffAt ℝ ∞ u (T q)) (hd : (T q,u (T q)) ∈ Q.domain) :
    P.op (transfer T A u) q = A q (Q.op u (T q)) := by
  rw [Formula.op,transfer_contract h.base h.frame hu,
    transfer_first (h.base.differentiableAt (by simp)) (h.frame.differentiableAt (by simp))
      (hu.differentiableAt (by simp))]
  simp only [transfer,h.symbol _ hd,h.source _ hd,add_sub_add_right_eq_sub,Formula.op,map_sub]
  rfl

theorem LocalSolution.transfer (hu : LocalSolution Q E u)
    (ht : MapsTo T D' E) (h : ∀ q ∈ D', Compatible P Q T A q) :
    LocalSolution P D' (Wave.transfer T A u) := by
  refine ⟨fun q hq => ?_,fun q hq => (h q hq).domain _ (hu.domain _ (ht hq)),?_⟩
  · exact (h q hq).frame.clm_apply ((hu.smooth _ (ht hq)).comp _ (h q hq).base)
  intro q hq
  rw [(h q hq).op (hu.smooth _ (ht hq)) (hu.domain _ (ht hq)),
    hu.equation _ (ht hq),map_zero]

end NullPenrose.Characteristic.Quasilinear.Wave
