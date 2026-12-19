import ResidualWidePairSingletonStallPadding
import PvsNPNativeBridge

/-! The post-singleton solver receives an NP-complete family. Both outcome
classes must contain misses at every fixed setting if P and NP differ. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.StallPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 700000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit

theorem pad_poly : ComputableInPolyTime pad C C := by
  have literal : ComputableInPolyTime (fun l : Literal Nat => (home l.1,l.2)) L L :=
    ((binary_mul' (const 16) id').comp (fst encNat encBool)).prod (snd encNat encBool)
  exact listAppend' (ComputableInPolyTime.map (ComputableInPolyTime.map literal)) (const padding)

attribute [local irreducible] pad LinearEncoding.reduce toEUThreeSAT toPositiveOneInExactThreeSATThree

private def linearSource (f : CNF Nat) : CNF Nat :=
  LinearEncoding.reduce (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))

private theorem linearSource_shape (f : CNF Nat) : HornPair.LinearThree (linearSource f) :=
  (LinearEncoding.reduce_linear (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))).1

def reduce (f : CNF Nat) : CNF Nat :=
  pad (linearSource f)

theorem reduce_poly : ComputableInPolyTime reduce C C := by
  have normalized : ComputableInPolyTime (fun f : CNF Nat =>
      toEUThreeSAT (toPositiveOneInExactThreeSATThree f)) C C :=
    computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree
  exact pad_poly.comp (LinearEncoding.reduce_poly.comp normalized)

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [reduce,pad_sat,linearSource,LinearEncoding.reduce_preserves,mem_EUThreeSAT_toEUThreeSAT_iff,
    mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

theorem reduce_linear (f : CNF Nat) : HornPair.LinearThree (reduce f) :=
  pad_linear (linearSource_shape f)

theorem reduce_stalls (f : CNF Nat) : IndexedProbing.Closure.finish (reduce f) = (true,none,reduce f) :=
  pad_stalls (linearSource_shape f)

def certified (f : CNF Nat) : Bool := geometryCheck f && stallsAtInput f

theorem certified_poly : ComputableInPolyTime certified C encBool :=
  bool_and' geometryCheck_poly stallsAtInput_poly

theorem reduce_certified (f : CNF Nat) : certified (reduce f) = true :=
  pad_routes_directly (linearSource_shape f)

attribute [local irreducible] reduce

def StalledSAT : Set (CNF Nat) := {f | certified f = true ∧ f.Satisfiable}

theorem reduction : PolyTimeReducible C C ThreeSAT StalledSAT :=
  ⟨reduce,reduce_poly,fun f => ⟨fun yes => ⟨reduce_certified f,(reduce_sat f).mpr yes⟩,
    fun yes => (reduce_sat f).mp yes.2⟩⟩

theorem language_hard : NPHard C StalledSAT := ThreeSAT_npHard.trans reduction

def recover (f : CNF Nat) : CNF Nat := if certified f then f else [[]]

theorem recover_poly : ComputableInPolyTime recover C C :=
  certified_poly.ite id' (const [[]])

theorem recover_exact (f : CNF Nat) : recover f ∈ ThreeSAT ↔ f ∈ StalledSAT := by
  change (recover f ∈ ThreeSAT) ↔ certified f = true ∧ f.Satisfiable
  cases reply : certified f with
  | false => simp [recover,reply,ThreeSAT,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
  | true =>
    have good := (geometryCheck_exact f).mp (Bool.and_eq_true_iff.mp reply).1
    have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => (good.pure.width r hr).le
    rw [recover,ite_eq_left reply]
    change ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable) ↔ true = true ∧ f.Satisfiable
    exact ⟨fun both => ⟨rfl,both.2⟩,fun both => ⟨width,both.2⟩⟩

theorem language_complete : NPComplete C StalledSAT := by
  have upper : PolyTimeReducible C C StalledSAT ThreeSAT :=
    ⟨recover,recover_poly,fun f => (recover_exact f).symm⟩
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem backend_on_reduction (k cap : Nat) (f : CNF Nat) :
    MatchingFrame.decideCNF k cap (reduce f) = IndexedProbing.later k cap (reduce f) := by
  change (if certified (reduce f) then IndexedProbing.later k cap (reduce f)
    else IndexedProbing.Closure.decideCNF k cap (reduce f)) = _
  exact ite_eq_left (reduce_certified f)

theorem backend_sound_on_reduction {k cap : Nat} {f : CNF Nat} {answer : Bool}
    (hit : IndexedProbing.later k cap (reduce f) = some answer) : answer = true ↔ f ∈ ThreeSAT := by
  have terminal := (MatchingFrame.decideCNF_agrees k cap (reduce f)).symm.trans
    ((backend_on_reduction k cap f).trans hit)
  exact (IndexedProbing.Closure.decideCNF_exact terminal).trans (reduce_sat f)

theorem P_eq_NP_if_backend_covers_value (k cap : Nat) (answer : Bool)
    (covers : ∀ f : CNF Nat, (answer = true ↔ f ∈ ThreeSAT) →
      IndexedProbing.later k cap (reduce f) = some answer) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  let fast (f : CNF Nat) : Bool :=
    if MatchingFrame.decideCNF k cap (reduce f) == some answer then answer else !answer
  have native : ComputableInPolyTime fast C encBool :=
    (beq ((MatchingFrame.decideCNF_poly k cap).comp reduce_poly) (const (some answer))).ite
      (const answer) (const (!answer))
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider fast native _ enc
  intro f
  have hit : MatchingFrame.decideCNF k cap (reduce f) = some answer ↔
      (answer = true ↔ f ∈ ThreeSAT) := by
    rw [backend_on_reduction]
    exact ⟨backend_sound_on_reduction,covers f⟩
  cases answer <;> simp [fast,beq_iff_eq,hit]

theorem backend_has_miss_of_ne (k cap : Nat) (answer : Bool)
    {A : Type} {enc : A ↪ List Bool} (separate : P enc ≠ NP enc) :
    ∃ f : CNF Nat, (answer = true ↔ f ∈ ThreeSAT) ∧
      IndexedProbing.later k cap (reduce f) = none := by
  classical
  by_contra no
  apply separate
  apply P_eq_NP_if_backend_covers_value k cap answer _ enc
  intro f correct
  cases reply : IndexedProbing.later k cap (reduce f) with
  | none => exact (no ⟨f,correct,reply⟩).elim
  | some x =>
    have same : x = answer := Bool.eq_iff_iff.mpr ((backend_sound_on_reduction reply).trans correct.symm)
    rw [same]

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.StallPadding

