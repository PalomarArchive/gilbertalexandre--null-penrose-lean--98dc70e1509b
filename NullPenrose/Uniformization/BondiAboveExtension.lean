module

public import NullPenrose.Uniformization.BondiAboveClip
public import NullPenrose.Uniformization.BondiAboveCurrent

/-!
# Smooth continuation of a Bondi–Sachs collar

Only the coefficient functions are reparameterized. Their gauge
conditions depend on the angular label and on positivity of the
radius. A neighborhood of every physical point is fixed, so both
the metric and its current there are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Sachs.Metric

open GeometricPullback

variable {C : Cut} {M N : Metric} {ε a : ℝ}

namespace Clip

variable (L : Clip C ε)

def map (z : Event) : Event := (L.f (z.1,z.2.2),z.2)

lemma map_smooth : ContDiff ℝ ∞ L.map :=
  (L.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd)).prodMk contDiff_snd

def field (F : Field) : Field := ⟨F.val ∘ L.map,F.smooth.comp L.map_smooth⟩

def metric (M : Metric) : Metric where
  h i j := L.field (M.h i j)
  U i := L.field (M.U i)
  Q := L.field M.Q
  V := L.field M.V

lemma valid {z : Event} (hr : 0 < z.1) (h : M.Valid (L.map z)) :
    (L.metric M).Valid z :=
  ⟨hr,h.lapse,h.tangent,h.symmetric,h.normal,h.area,h.positive⟩

lemma regular (ha : 0 < a)
    (h : ∀ r (x : Sph), C.radius (pt x) - ε < r → M.RegularAt (point r x)) :
    (L.metric M).Regular a := by
  refine ⟨ha,fun t ht x => ?_⟩
  have hh : M.RegularAt (L.map (point t x)) := h _ x (L.lands t x)
  have hp : 0 < (point t x).1 := ha.trans ht
  filter_upwards [(L.map_smooth.continuous.tendsto _).eventually hh,
    continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds hp)] with z hz hp'
  exact fun hx => L.valid hp' (hz hx)

lemma same (M : Metric) {z : Event} (hz : L.f (z.1,z.2.2) = z.1) : M.Same (L.metric M) z := by
  have he : L.map z = z := by rw [map,hz]
  have H (F : Field) : F.val z = (L.field F).val z := congrArg F.val he.symm
  exact ⟨fun _ _ => H _,H _,fun _ => H _,H _⟩

lemma agrees (M : Metric) : M.Agrees (L.metric M) C := by
  intro t x ht
  have hc : Continuous (fun z : Event => (z.1,z.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  have hi := (hc.tendsto (point t x)).eventually (L.fix t x ht)
  exact hi.mono fun _ hz => L.same M hz

lemma unchanged (M : Metric) : ∃ b : ℝ, ∀ z : Event, b ≤ z.1 → M.Same (L.metric M) z := by
  obtain ⟨b,hb⟩ := L.far
  exact ⟨b,fun z hz => L.same M (hb _ hz _)⟩

end Clip

namespace RegularAbove

variable (h : M.RegularAbove C)
include h

theorem continuation {a : ℝ} (ha : 0 < a) :
    ∃ N : Metric, N.Regular a ∧ M.Agrees N C ∧
      ∃ b : ℝ, ∀ z : Event, b ≤ z.1 → M.Same N z := by
  obtain ⟨ε,hε,hv⟩ := h.thickness
  obtain ⟨L⟩ := Clip.exists C hε
  exact ⟨L.metric M,L.regular ha hv,L.agrees M,L.unchanged M⟩

theorem extend :
    ∃ (a : ℝ) (N : Metric), (∀ x : Sph, a < C.radius (pt x)) ∧ N.Regular a ∧ M.Agrees N C := by
  obtain ⟨a,ha,ha'⟩ := Canonical.lower_radius C.smooth.continuous
    (fun x => C.positive (pt x))
  obtain ⟨N,hN,hg,_⟩ := h.continuation ha
  exact ⟨a,N,ha',hN,hg⟩

end RegularAbove

end Luminosity.Sachs.Metric

end NullPenrose.Uniformization.Bondi
end
