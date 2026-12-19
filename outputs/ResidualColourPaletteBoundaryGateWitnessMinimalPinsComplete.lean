import ResidualColourPaletteBoundaryGateWitnessMinimalPinsLogic

/-! The unrestricted calculus is complete. This finite construction is a
logical witness for the closure, separate from the executable width-three
path. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

inductive Derives (o : Oracle) (seed : CNF Nat) : Clause Nat → Prop
  | input {r : Clause Nat} (member : r ∈ seed) : Derives o seed r
  | resolve {u v : Clause Nat} {l m : Lit}
      (left : Derives o seed u) (right : Derives o seed v)
      (inLeft : l ∈ u) (inRight : m ∈ v) (edge : conflict (o,l,m) = true) :
      Derives o seed (resolvent ((u,v),l,m))

def allWords (seed : CNF Nat) : CNF Nat :=
  (List.range (seed.flatten.length+1)).flatMap (words seed.flatten)

noncomputable def finiteCatalog (o : Oracle) (seed : CNF Nat) : CNF Nat := by
  classical
  exact seed ++ (allWords seed).filter (fun r => Decidable.decide (Derives o seed r))

theorem derivation_alphabet {o : Oracle} {seed : CNF Nat} {r : Clause Nat} (proof : Derives o seed r) :
    r ⊆ seed.flatten := by
  induction proof with
  | input member =>
    intro l seen
    exact List.mem_flatten.mpr ⟨_,member,seen⟩
  | resolve left right inLeft inRight edge leftIH rightIH =>
    intro l seen
    rcases mem_resolvent.mp seen with ⟨inU,_⟩ | ⟨inV,_⟩
    · exact leftIH inU
    · exact rightIH inV

private theorem derived_nodup {o : Oracle} {seed : CNF Nat} {r : Clause Nat}
    (proof : Derives o seed r) (new : r ∉ seed) : r.Nodup := by
  cases proof with
  | input member => exact (new member).elim
  | resolve => exact List.nodup_dedup _

theorem finiteCatalog_mem {o : Oracle} {seed : CNF Nat} {r : Clause Nat} :
    r ∈ finiteCatalog o seed ↔ Derives o seed r := by
  classical
  unfold finiteCatalog
  constructor
  · intro h
    rcases List.mem_append.mp h with original | entailed
    · exact .input original
    · exact of_decide_eq_true (List.mem_filter.mp entailed).2
  · intro proof
    by_cases original : r ∈ seed
    · exact List.mem_append_left _ original
    have sub := derivation_alphabet proof
    have len := (derived_nodup proof original).length_le_of_subset sub
    have range : r.length ∈ List.range (seed.flatten.length+1) := List.mem_range.mpr (by omega)
    have listed : r ∈ allWords seed :=
      List.mem_flatMap.mpr ⟨r.length,range,words_mem.mpr ⟨rfl,sub⟩⟩
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨listed,decide_eq_true proof⟩)

theorem finiteCatalog_unrestricted (o : Oracle) (seed : CNF Nat) :
    Unrestricted o (finiteCatalog o seed) := by
  intro u hu v hv l hl m hm bad
  exact finiteCatalog_mem.mpr (.resolve (finiteCatalog_mem.mp hu) (finiteCatalog_mem.mp hv) hl hm bad)

theorem derivation_sound {b seed : CNF Nat} (thin : Binary b) {r : Clause Nat}
    (proof : Derives (build b) seed r) :
    BinarySubclause.Entails (b ++ seed) r := by
  intro a all
  have parts := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans all)
  induction proof with
  | input member => exact (CNF.eval_eq_true_iff ..).mp parts.2 _ member
  | resolve left right inLeft inRight edge leftIH rightIH =>
    exact resolvent_exact thin edge a (by simp [CNF.eval_append,CNF.eval_cons,parts.1,leftIH,rightIH])

theorem derives_empty_iff_unsat {b seed : CNF Nat} (thin : Binary b) (live : b.Satisfiable) :
    Derives (build b) seed [] ↔ ¬ (b ++ seed).Satisfiable := by
  constructor
  · rintro proof ⟨a,valid⟩
    exact Bool.false_ne_true (derivation_sound thin proof a valid)
  · intro impossible
    by_contra noProof
    have nonempty : [] ∉ finiteCatalog (build b) seed := fun found => noProof (finiteCatalog_mem.mp found)
    have result := (unrestricted_closed_sat thin live (finiteCatalog_unrestricted _ _)).mpr nonempty
    obtain ⟨a,valid⟩ := result
    have parts := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans valid)
    have original : seed.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp parts.2 r (finiteCatalog_mem.mpr (.input hr))
    exact impossible ⟨a,by simp [CNF.eval_append,parts.1,original]⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins