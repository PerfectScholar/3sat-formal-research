import ResidualScopeGuardStarTriangleFreePacketNative
import ModThreeCoordinateMasksSolve

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open ModThreeDense (F)

set_option maxHeartbeats 1700000
set_option maxRecDepth 15500

abbrev Trips := List Periods.Barrier.Triple

def triples (f : CNF Nat) : Trips := f.map Periods.Barrier.triple

def board (f : CNF Nat) : ModThreeDense.Input := Periods.Counting.compile (triples f)

private theorem truth : ∀ a b c : Bool,
    ((List.countP id [a,b,c] == 1) = true) ↔
      Periods.Counting.fromBool a + Periods.Counting.fromBool b + Periods.Counting.fromBool c = 1 := by
  decide +kernel

private theorem row_model {r : Clause Nat} (width : r.length = 3)
    (pos : ∀ l ∈ r,l.2 = true) (a : Nat → Bool) :
    r.evalOne a = true ↔ Periods.Counting.sumAt (Periods.Barrier.triple r) (Periods.Counting.fromBool ∘ a) = 1 := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl⟩ := List.length_eq_three.mp width
  have hb := pos (x,b) (by simp)
  have hc := pos (y,c) (by simp)
  have hd := pos (z,d) (by simp)
  change b = true at hb
  change c = true at hc
  change d = true at hd
  subst b
  subst c
  subst d
  simpa [Clause.evalOne,List.countP_cons,Periods.Barrier.triple,Periods.Counting.sumAt,
    Function.comp_def,Literal.eval] using truth (a x) (a y) (a z)

theorem models_iff {f : CNF Nat} (width : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true) (a : Nat → Bool) :
    Periods.Counting.Models (triples f) (Periods.Counting.fromBool ∘ a) ↔ f.evalOne a = true := by
  simp only [Periods.Counting.Models,triples,List.forall_mem_map,CNF.evalOne_eq_true_iff]
  exact forall₂_congr fun r hr => (row_model (width r hr).1 ((OneSAT.positiveCheck_iff _).mp positive r hr) a).symm

private theorem elem_of_boolean : ∀ x : F,x ≠ 2 → Periods.Counting.fromBool (x == 1) = x := by
  decide +kernel

private theorem boolean_ne_two : ∀ b : Bool,Periods.Counting.fromBool b ≠ 2 := by
  decide +kernel

private theorem lift_bits {names : List Nat} (nd : names.Nodup) {xs : List F}
    (len : xs.length = names.length) (good : ∀ x ∈ xs,x ≠ 2) :
    ∃ a : Nat → Bool,names.map (Periods.Counting.fromBool ∘ a) = xs := by
  let a (v : Nat) := xs.getD (names.idxOf v) 0 == 1
  refine ⟨a,List.ext_getElem (by simpa using len.symm) ?_⟩
  intro i h hx
  have fits : i < names.length := by simpa using h
  simp only [List.getElem_map,Function.comp_apply,a,nd.idxOf_getElem i fits,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,Option.getD_some]
  exact elem_of_boolean _ (good xs[i] (List.getElem_mem hx))

theorem board_exact {f : CNF Nat} (width : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true) :
    ModThreeDense.CoordinateMasks.BooleanSat (board f) ↔ f.OneSatisfiable := by
  let ts := triples f
  let names := Periods.Counting.columns ts
  have eqW : (board f).width = names.length := rfl
  constructor
  · rintro ⟨xs,len,model,good⟩
    have nd : names.Nodup := List.nodup_dedup _
    obtain ⟨a,represented⟩ := lift_bits nd (len.trans eqW) good
    have held : ModThreeDense.Holds (Periods.Counting.compile ts).rows
        ((Periods.Counting.columns ts).map (Periods.Counting.fromBool ∘ a)) :=
      represented.symm ▸ model
    exact ⟨a,(models_iff width positive a).mp ((Periods.Counting.holds_compile ts _).mp held)⟩
  · rintro ⟨a,model⟩
    refine ⟨names.map (Periods.Counting.fromBool ∘ a), (List.length_map _).trans eqW.symm,
      (Periods.Counting.holds_compile ts _).mpr ((models_iff width positive a).mpr model),?_⟩
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact boolean_ne_two (a v)

def vote (f : CNF Nat) : Option Bool :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then ModThreeDense.CoordinateMasks.solve (board f) else none

theorem vote_exact {f : CNF Nat} {b : Bool} (hit : vote f = some b) :
    b = true ↔ f.OneSatisfiable := by
  unfold vote at hit
  split at hit
  · rename_i shape
    obtain ⟨w,pos⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp shape
    exact (ModThreeDense.CoordinateMasks.solve_exact hit).trans (board_exact w pos)
  · simp at hit

def tryMasks (g : Padding.Gadget) (f : CNF Nat) : Option Bool := (recover g f).elim none vote

theorem tryMasks_exact {g : Padding.Gadget} {f : CNF Nat} {b : Bool} (hit : tryMasks g f = some b) :
    b = true ↔ f.Satisfiable := by
  cases received : recover g f with
  | none => simp [tryMasks,received] at hit
  | some out =>
    have yes : vote out = some b := by simpa [tryMasks,received] using hit
    exact (vote_exact yes).trans (recover_exact received)

def decide (g : Padding.Gadget) (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryMasks g f).orElse (fun _ => Raw.decide g k cap f)

theorem decide_exact {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decide g k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases current : tryMasks g f with
  | none => exact Raw.decide_exact (by simpa [decide,current] using hit)
  | some c =>
    have eq : c = b := by simpa [decide,current] using hit
    subst c
    exact tryMasks_exact current

theorem tryMasks_on_images (g : Padding.Gadget) (f : CNF Nat) :
    tryMasks g (FeedbackPadding.pad (compactThreeSAT g f)) =
      vote (toPositiveOneInExactThreeSATThree f) := by
  simp [tryMasks,recover_on_images]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet

