module

public import NullPenrose.Characteristic.QuasilinearCrossGauge
public import NullPenrose.Characteristic.QuasilinearCrossEinstein
public import NullPenrose.Restart.GaugeStereoCovariance

/-!
# Crossing with revised gauge sources on the stereographic atlas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Einstein Crossing
open NullPenrose.Characteristic.Quasilinear.Wave
open NullPenrose.ShearedFit.RN.Pulse.Development
open scoped Matrix.Norms.Operator

variable {S : Sources} {R : LegSources 0} {i : Bool}
  {a a' b U V W ν : ℝ} {q : Slice} {Ω : Set Plane} {f g r : Slice → Value}

def Sources.ShortAgreement (S : Sources) (R : LegSources 0)
    (i : Bool) (a : ℝ) (Ω : Set Plane) : Prop :=
  ∀ s ∈ Ioo a 0, ∀ x ∈ Ω, S.h i (toChart (s,0,x)) = R.h i (toChart (s,0,x)) ∧
    S.ψ i (toChart (s,0,x)) = R.ψ i (toChart (s,0,x))

theorem Sources.ShortAgreement.near (h : S.ShortAgreement R i a Ω)
    (ho : IsOpen Ω) (ht : a < q.1) (hx : q.2.2 ∈ Ω) :
    ∀ᶠ p in 𝓝 (toChart q), p 1 < 0 →
      S.h i (short p) = R.h i (short p) ∧ S.ψ i (short p) = R.ψ i (short p) := by
  have hc : Continuous (fun p : Spacetime => (fromChart p).2.2) :=
    continuous_snd.comp (continuous_snd.comp fromChart.continuous)
  have hy : (fromChart (toChart q)).2.2 ∈ Ω := by rwa [from_to]
  have hh : a < toChart q 1 := ht
  filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hh),
    hc.continuousAt.eventually (ho.eventually_mem hy)] with p hp hp'
  intro h₁
  have he : short p = toChart (p 1,0,(fromChart p).2.2) := by
    ext k
    fin_cases k <;> rfl
  rw [he]
  exact h _ ⟨hp,h₁⟩ _ hp'

theorem Sources.short_of_trace (h : TraceMatch f g a Ω) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (ho : IsOpen Ω)
    (hs : ∀ s ∈ Ioo a 0, ∀ x ∈ Ω, errors (S.data i) f (s,0,x) = 0)
    (hr : ∀ s ∈ Ioo a 0, ∀ x ∈ Ω, errors ((S.revise_short R).data i) g (s,0,x) = 0) :
    S.ShortAgreement R i a Ω := by
  intro s ht x hx
  let p : Slice := (s,0,x)
  obtain ⟨he,hd⟩ := h.full_first hf hg ho (q := p) ht.1 ht.2.le hx rfl
  have h₀ : errors ((S.revise_short R).data i) f p = 0 := by
    rw [errors_congr _ hf hg he hd]
    exact hr s ht x hx
  have h₁ : errors (S.data i) f p = 0 := hs s ht x hx
  let B := S.data i
  let C := (S.revise_short R).data i
  have hh : B.C (metric f) (toChart p) = 0 := congrArg Prod.fst h₁
  have he' : B.Υ (metric f) (potential f) (toChart p) = 0 := congrArg Prod.snd h₁
  have hh' : C.C (metric f) (toChart p) = 0 := congrArg Prod.fst h₀
  have hl' : C.Υ (metric f) (potential f) (toChart p) = 0 := congrArg Prod.snd h₀
  obtain ⟨hu,hv⟩ := S.revised_trace R (i := i) (p := toChart p) rfl
  simp only [Actual.wave_change (B := B) (B' := C) rfl,hh,zero_add] at hh'
  simp only [Actual.lorenz_change (B := B) (B' := C) rfl,he',zero_add] at hl'
  exact ⟨(sub_eq_zero.mp hh').trans hu,(sub_eq_zero.mp hl').trans hv⟩

theorem Sources.ShortAgreement.actual (h : S.ShortAgreement R i a Ω)
    (ho : IsOpen Ω) (ht : a < q.1) (hq : q.1 ≤ 0) (hx : q.2.2 ∈ Ω)
    (hf : Actual (S.data i) ν f q) : Actual ((S.revise_short R).data i) ν f q := by
  obtain ⟨hh,he,hd,hψ⟩ := S.revised_first R (p := toChart q) hq (h.near ho ht hx)
  exact hf.sources_congr (B' := (S.revise_short R).data i) rfl hh he hd hψ

theorem Sources.ShortAgreement.known (h : S.ShortAgreement R i a Ω)
    (ho : IsOpen Ω) (ht : a < a')
    (hf : KnownSide (formula (S.data i) ν) f r a' V Ω) :
    KnownSide (formula ((S.revise_short R).data i) ν) f r a' V Ω := by
  refine ⟨hf.smooth,?_,hf.trace⟩
  intro p hp
  refine ⟨(hf.equation p hp).1,?_⟩
  rw [S.revised_op R hp.1.2 (h.near ho (ht.trans_le hp.1.1) hp.2.2)]
  exact (hf.equation p hp).2

variable {u v w : Bool → Slice → Value} {Z : Bool → Set Slice}

theorem Sources.paste (h₀ : a < a') (ha : a' < 0) (hb : 0 < b)
    (hw : 0 < W) (hv : W ≤ V) (hr : ∀ i, ContDiff ℝ ∞ (v i))
    (hs : ∀ i, S.ShortAgreement R i a (cover.angle i).target)
    (hf : ∀ i, KnownSide (formula (S.data i) ν) (u i) (v i) a' V (cover.angle i).target)
    (he : ConsistentStrip cover u action a' 0 V)
    (hp : ∀ i, ∀ q ∈ strip a' 0 V (cover.common i i), Actual (S.data i) ν (u i) q)
    (hg : Development cover (S.revise_short R).data ν v w action b W) :
    TwoSided cover (S.revise_short R).data ν u w action a' b W := by
  refine paste_actual ha hb hw hv hr
    (fun i => (hs i).known (cover.angle i).open_target h₀ (hf i)) he ?_ hg
  exact fun i q hq => (hs i).actual (cover.angle i).open_target
    (h₀.trans_le hq.1.1) hq.1.2 (cover.common_subset i i hq.2.2).1 (hp i q hq)

/-- The revised sources and the finite stereographic cover furnish a
single physical neighborhood of the interior of the reversed null leg. -/
theorem Sources.crossing (h₀ : a < a') (ha : a' < 0) (hu : 0 < U)
    (hw : 0 < W) (hv : W < V) (hr : ∀ i, ContDiff ℝ ∞ (v i))
    (hs : ∀ i, S.ShortAgreement R i a (cover.angle i).target)
    (ho : ∀ i, IsOpen (Z i))
    (hi : ∀ i, Initial ((S.revise_short R).data i) ν (v i) (Z i))
    (hz : ∀ i, longLeg V (closure (cover.angle i).target) ⊆ Z i)
    (hax : ∀ i j, ∀ q ∈ slab U V (cover.overlap i j), q ∈ axes →
      v i q = transfer (cover.change i j) (action i j) (v j) q)
    (hf : ∀ i, KnownSide (formula (S.data i) ν) (u i) (v i) a' V (cover.angle i).target)
    (he : ConsistentStrip cover u action a' 0 V)
    (hp : ∀ i, ∀ q ∈ strip a' 0 V (cover.common i i), Actual (S.data i) ν (u i) q) :
    ∃ b ∈ Ioo 0 U, ∃ w, Development cover (S.revise_short R).data ν v w action b W ∧
      TwoSided cover (S.revise_short R).data ν u w action a' b W := by
  obtain ⟨d,hd,m,hm⟩ := atlas hu hw hv hr ho hi target_compact hz
    ((S.revise_short R).equation_covariant ν U V) hax
  exact ⟨d,hd,m,hm,S.paste h₀ ha hd.1 hw hv.le hr hs hf he hp hm⟩

end NullPenrose.Characteristic.Goursat.Chart.Stereo
