module

public import NullPenrose.Restart.CornerRecursion

/-!
# Two characteristic presentations of one second-order system
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace Reduction

open Transverse

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def swapL : Tube E →L[ℝ] Tube E :=
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  let q := ContinuousLinearMap.snd ℝ ℝ (ℝ × E)
  ((ContinuousLinearMap.fst ℝ ℝ E).comp q).prod
    (u.prod ((ContinuousLinearMap.snd ℝ ℝ E).comp q))

def angular (x : E) : Tube E := (0,0,x)

variable {f : Tube E → F}

theorem D_exchange (hf : ContDiff ℝ ∞ f) (v : Tube E) :
    D v (exchange f) = exchange (D (swapL v) f) := by
  funext p
  change fderiv ℝ (f ∘ swapL) p v = _
  rw [fderiv_comp p (hf.differentiable (by simp) _) swapL.differentiableAt,
    (swapL (E := E)).fderiv]
  rfl

theorem DD_exchange (hf : ContDiff ℝ ∞ f) (v w : Tube E) :
    D v (D w (exchange f)) = exchange (D (swapL v) (D (swapL w) f)) := by
  rw [D_exchange hf w, D_exchange (D_smooth hf _)]

theorem second_tangent (hf : ContDiff ℝ ∞ f) (p : Tube E) (v w : ℝ × E) :
    tangent (tangent f) p v w = D (0,v) (D (0,w) f) p := by
  have h := J_linear (ContinuousLinearMap.apply ℝ F w) (tangent_smooth hf) 1 (0,v) p
  exact h.symm

abbrev Core (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Tube E × F) × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) × F × F

def angRestrict : ((ℝ × E) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
  (ContinuousLinearMap.inr ℝ ℝ E).precomp F

def angRestrict₂ : ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] F) →L[ℝ] E →L[ℝ] E →L[ℝ] F :=
  (ContinuousLinearMap.postcomp E angRestrict).comp angRestrict

def restrictCore (z : State E F × F) : Core E F :=
  (z.1.1, angRestrict z.1.2.1, angRestrict₂ z.1.2.2, z.2, z.1.2.1 (1,0))

def coreSwap (z : Core E F) : Core E F :=
  ((swapL z.1.1,z.1.2),z.2.1,z.2.2.1,z.2.2.2.2,z.2.2.2.1)

def core (f : Tube E → F) (p : Tube E) := restrictCore (augment f p)

theorem core_exchange (hf : ContDiff ℝ ∞ f) (p : Tube E) :
    coreSwap (core (exchange f) p) = core f (swapL p) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · apply ContinuousLinearMap.ext
    intro x
    exact congrFun (D_exchange hf (angular x)) p
  · apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    change tangent (tangent (exchange f)) p (0,x) (0,y) =
      tangent (tangent f) (swapL p) (0,x) (0,y)
    rw [second_tangent (exchange_smooth hf), second_tangent hf]
    exact congrFun (DD_exchange hf (angular x) (angular y)) p
  · exact congrFun (D_exchange hf (eV E)) p
  · exact congrFun (D_exchange hf (eU E)) p

/-- Coefficients of ∂ᵤ², ∂ᵥ², ∂ᵤ∂ᵥ, ∂ₓ∂ᵤ, ∂ₓ∂ᵥ, and all remaining
terms including angular second derivatives. Each cross coefficient includes
the sum over the two orders of differentiation. -/
structure Reduced (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  uu : Tube E × F → ℝ
  vv : Tube E × F → ℝ
  uv : Tube E × F → ℝ
  xu : Tube E × F → E
  xv : Tube E × F → E
  rest : Core E F → F
  huu : ContDiff ℝ ∞ uu
  hvv : ContDiff ℝ ∞ vv
  huv : ContDiff ℝ ∞ uv
  hxu : ContDiff ℝ ∞ xu
  hxv : ContDiff ℝ ∞ xv
  hrest : ContDiff ℝ ∞ rest

namespace Reduced

variable (P : Reduced E F)

def terms (z : State E F × F) :=
  P.vv z.1.1 • z.1.2.2 (1,0) (1,0) +
    z.1.2.2 (0,P.xv z.1.1) (1,0) + P.rest (restrictCore z)

theorem terms_smooth : ContDiff ℝ ∞ P.terms := by
  have hr : ContDiff ℝ ∞ (restrictCore (E := E) (F := F)) := by
    unfold restrictCore
    fun_prop
  have h₁ := P.hvv
  have h₂ := P.hxv
  have h₃ := P.hrest
  unfold terms
  fun_prop

def wave : Wave E F where
  a := P.uu
  b := fun z => (P.uv z,P.xu z)
  q := P.terms
  ha := P.huu
  hb := P.huv.prodMk P.hxu
  hq := P.terms_smooth

def swapBase (p : Tube E × F) := (swapL p.1,p.2)

def reverse : Reduced E F where
  uu := P.vv ∘ swapBase
  vv := P.uu ∘ swapBase
  uv := P.uv ∘ swapBase
  xu := P.xv ∘ swapBase
  xv := P.xu ∘ swapBase
  rest := P.rest ∘ coreSwap
  huu := P.hvv.comp (by unfold swapBase; fun_prop)
  hvv := P.huu.comp (by unfold swapBase; fun_prop)
  huv := P.huv.comp (by unfold swapBase; fun_prop)
  hxu := P.hxv.comp (by unfold swapBase; fun_prop)
  hxv := P.hxu.comp (by unfold swapBase; fun_prop)
  hrest := P.hrest.comp (by unfold coreSwap; fun_prop)

def op (f : Tube E → F) (p : Tube E) :=
  P.uu (graph f p) • D (eU E) (D (eU E) f) p +
    (P.uv (graph f p) • D (eU E) (D (eV E) f) p +
      D (angular (P.xu (graph f p))) (D (eU E) f) p) +
    (P.vv (graph f p) • D (eV E) (D (eV E) f) p +
      D (angular (P.xv (graph f p))) (D (eV E) f) p + P.rest (core f p))

theorem mixed_identity (hf : ContDiff ℝ ∞ f) (p : Tube E) (c : ℝ) (x : E) :
    tangent (normal f) p (c,x) =
      c • D (eU E) (D (eV E) f) p + D (angular x) (D (eU E) f) p := by
  rw [show (c,x) = c • ((1:ℝ),(0:E)) + (0,x) by simp [Prod.smul_mk, Prod.mk_add_mk],
    map_add, map_smul, D_comm hf (eU E) (eV E)]
  rfl

theorem wave_op (hf : ContDiff ℝ ∞ f) : P.wave.op f = P.op f := by
  funext p
  change P.uu (graph f p) • normal (normal f) p +
    tangent (normal f) p (P.uv (graph f p),P.xu (graph f p)) +
    (P.vv (graph f p) • tangent (tangent f) p (1,0) (1,0) +
      tangent (tangent f) p (0,P.xv (graph f p)) (1,0) + P.rest (core f p)) = _
  rw [mixed_identity hf, second_tangent hf, second_tangent hf]
  rfl

theorem op_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (P.op f) :=
  P.wave_op hf ▸ P.wave.op_smooth hf

theorem dual : P.wave.Dual P.reverse.wave := by
  intro u hu
  rw [P.reverse.wave_op (exchange_smooth hu), P.wave_op hu]
  funext p
  have hs : swapBase (graph (exchange u) p) = graph u (swapL p) := rfl
  change P.reverse.op (exchange u) p = P.op u (swapL p)
  simp only [op, reverse, Function.comp_apply, hs, DD_exchange hu, core_exchange hu]
  have h (v w : Tube E) : exchange (D v (D w u)) p = D v (D w u) (swapL p) := rfl
  simp only [h, show swapL (eU E) = eV E by rfl, show swapL (eV E) = eU E by rfl,
    show ∀ x : E, swapL (angular x) = angular x from fun _ => rfl,
    D_comm hu (eV E) (eU E)]
  abel

/-- Null conditions at the level of the fields on each leg. -/
def Axes (f : Tube E → F) : Prop :=
  (∀ z : ℝ × E, P.uu (graph f (0,z)) = 0 ∧ P.uv (graph f (0,z)) = -2 ∧
    P.xu (graph f (0,z)) = 0) ∧
  (∀ z : ℝ × E, P.vv (graph f (z.1,0,z.2)) = 0 ∧ P.uv (graph f (z.1,0,z.2)) = -2 ∧
    P.xv (graph f (z.1,0,z.2)) = 0)

theorem null_first (h : P.Axes f) : P.wave.NullLeg f :=
  fun z => ⟨(h.1 z).1, Prod.ext (h.1 z).2.1 (h.1 z).2.2⟩

theorem null_second (h : P.Axes f) : P.reverse.wave.NullLeg (exchange f) :=
  fun z => ⟨(h.2 z).1, Prod.ext (h.2 z).2.1 (h.2 z).2.2⟩

theorem jets [FiniteDimensional ℝ E] [CompleteSpace F]
    (hf : ContDiff ℝ ∞ f) (h : P.Axes f)
    (hu : ∀ v x, P.op f (0,v,x) = 0) (hv : ∀ u x, P.op f (u,0,x) = 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ (∀ k ≤ 1, jetU k g = jetU k f ∧ jetV k g = jetV k f) ∧
      (∀ k, jetU k (P.op g) = 0) ∧ ∀ k, jetV k (P.op g) = 0 := by
  have hu' : jetU 0 (P.wave.op f) = 0 := by
    rw [P.wave_op hf]
    exact funext fun z => hu z.1 z.2
  have hv' : jetV 0 (P.wave.op f) = 0 := by
    rw [P.wave_op hf]
    exact funext fun z => hv z.1 z.2
  obtain ⟨g,hg,h₁,h₂,h₃,h₄⟩ :=
    Wave.solve_corner P.dual hf (P.null_first h) (P.null_second h) hu' hv'
  rw [P.wave_op hg] at h₃ h₄
  exact ⟨g,hg,fun k hk => ⟨((through_iff hf hg).mp h₁ k hk).symm,
      ((through_iff (exchange_smooth hf) (exchange_smooth hg)).mp h₂ k hk).symm⟩,h₃,h₄⟩

end Reduced

end Reduction

end

end NullPenrose.Characteristic.Goursat
