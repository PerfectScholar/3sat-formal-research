import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientEvidence
import CslibFrontier.Computability.Complexity.Problems.XORSAT

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient

open Cslib.Logic.PL Cslib.Complexity
open ParityReach (Edge)
open SignedPropagationSubstitution (signedValue rewrite)

local notation "restore" => SignedPropagationSubstitution.restore
local notation "rename" => SignedPropagationSubstitution.rename

set_option maxRecDepth 18500
set_option maxHeartbeats 2450000

def paritySystem (es : List Edge) : XORSAT.System := es.map (fun e => ⟨[e.1,e.2.1],e.2.2⟩)

theorem parity_exact (es : List Edge) (a : Nat → Bool) :
    (paritySystem es).Holds a ↔ ∀ e ∈ es, (a e.1 ^^ a e.2.1) = e.2.2 := by
  simp only [paritySystem,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor]

def consistent (f : Formula) : Bool := XORSAT.solve (paritySystem (edges f))

theorem consistent_of_model {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) : consistent f = true :=
  (XORSAT.solve_eq_true_iff _).mpr ⟨a,(parity_exact ..).mpr (edges_sound model)⟩

def assignment (f : Formula) : Nat → Nat × Bool := HornPair.assignmentAt f (edges f)

def compact (f : Formula) : Formula := normalize (HornPair.quotientWith f (edges f))

def prepare (f : Formula) : Formula := if consistent f then compact f else [[]]

private theorem xor_offsets (value first second : Bool) :
    (signedValue value first ^^ signedValue value second) = (first ^^ second) := by
  cases value <;> cases first <;> cases second <;> rfl

theorem restore_edges_with {f : Formula} {es : List Edge}
    (ok : XORSAT.solve (paritySystem es) = true)
    (live : ∀ e ∈ es, e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars) (a : Nat → Bool) :
    ∀ e ∈ es, (restore (HornPair.assignmentAt f es) a e.1 ^^
      restore (HornPair.assignmentAt f es) a e.2.1) = e.2.2 := by
  obtain ⟨b,model⟩ := (XORSAT.solve_eq_true_iff _).mp ok
  have holds := (parity_exact ..).mp model
  rintro ⟨u,v,p⟩ hit
  obtain ⟨left,right⟩ := live _ hit
  have same := HornPair.same_representative hit left
  have eqU := HornPair.assignmentAt_forced left holds
  have eqV := HornPair.assignmentAt_forced right holds
  let assign := HornPair.assignmentAt f es
  change (assign u).1 = (assign v).1 at same
  change signedValue (b (assign u).1) (assign u).2 = b u at eqU
  change signedValue (b (assign v).1) (assign v).2 = b v at eqV
  have rhs : (signedValue (b (assign u).1) (assign u).2 ^^
      signedValue (b (assign v).1) (assign v).2) = p :=
    (congrArg₂ Bool.xor eqU eqV).trans (holds (u,v,p) hit)
  change (signedValue (a (assign u).1) (assign u).2 ^^
    signedValue (a (assign v).1) (assign v).2) = p
  rw [same,xor_offsets] at rhs ⊢
  exact rhs

theorem restore_edges {f : Formula} (ok : consistent f = true) (a : Nat → Bool) :
    ∀ e ∈ edges f, (restore (assignment f) a e.1 ^^ restore (assignment f) a e.2.1) = e.2.2 :=
  restore_edges_with ok (fun _ hit => ⟨(edges_live hit).1,(edges_live hit).2.1⟩) a

private theorem rewrite_nae (s : Nat → Nat × Bool) (f : Formula) (a : Nat → Bool) :
    (rewrite s f).evalNAE a = f.evalNAE (restore s a) := by
  have flips : restore s (fun x => !(a x)) = (fun x => !(restore s a x)) := by
    funext x
    by_cases flag : (s x).2 = true <;> simp [SignedPropagationSubstitution.restore,signedValue,flag]
  rw [CNF.evalNAE,CNF.evalNAE,SignedPropagationSubstitution.rewrite_eval,
    SignedPropagationSubstitution.rewrite_eval,flips]

theorem compact_projects_with (f : Formula) (es : List Edge) (a : Nat → Bool) :
    (normalize (HornPair.quotientWith f es)).evalNAE a = true ↔
      f.evalNAE (restore (HornPair.assignmentAt f es) a) = true := by
  rw [normalize_exact,HornPair.quotientWith,rewrite_nae]

theorem compact_projects (f : Formula) (a : Nat → Bool) :
    (compact f).evalNAE a = true ↔ f.evalNAE (restore (assignment f) a) = true :=
  compact_projects_with f (edges f) a

theorem source_model_fixed {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) {x : Nat}
    (live : x ∈ f.vars) : restore (assignment f) a x = a x := HornPair.assignmentAt_forced live (edges_sound model)

theorem prepare_projects (f : Formula) (a : Nat → Bool) :
    (prepare f).evalNAE a = true ↔ f.evalNAE (restore (assignment f) a) = true := by
  cases ok : consistent f
  · have no : f.evalNAE (restore (assignment f) a) ≠ true := fun yes => by
      have pass := consistent_of_model yes
      rw [ok] at pass
      contradiction
    exact iff_of_false (by simp [prepare,ok,CNF.evalNAE,CNF.eval_cons,Clause.eval_nil]) no
  · simpa [prepare,ok] using compact_projects f a

theorem prepare_sat (f : Formula) : (prepare f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(prepare_projects f a).mp model⟩
  · rintro ⟨a,model⟩
    have same := CNF.evalNAE_congr (fun x live => source_model_fixed model live)
    exact ⟨a,(prepare_projects f a).mpr (same.trans model)⟩

private theorem norm_vars {f : Formula} : (normalize f).vars ⊆ f.vars := by
  intro x used
  obtain ⟨r,inNorm,sgn,here⟩ := CNF.mem_vars.mp used
  obtain ⟨old,inF,cleaned⟩ := List.mem_flatMap.mp inNorm
  unfold clean at cleaned
  split at cleaned
  · exact (List.not_mem_nil cleaned).elim
  · obtain rfl := List.mem_singleton.mp cleaned
    exact CNF.mem_vars.mpr ⟨old,inF,sgn,List.mem_dedup.mp here⟩

theorem prepare_no_new_names (f : Formula) : (prepare f).vars ⊆ f.vars := by
  unfold prepare
  split
  · exact fun _ used => HornPair.quotientWith_names f _ (norm_vars used)
  · exact fun x used => by simp [vars_cons,vars_nil] at used

theorem prepare_strict {f : Formula} {e : Edge} (hit : e ∈ edges f) : (prepare f).numVars < f.numVars := by
  obtain ⟨u,v,b⟩ := e
  obtain ⟨left,right,apart⟩ := edges_live hit
  have dropped := HornPair.quotientWith_strict hit left right apart
  unfold prepare
  split
  · apply Nat.lt_of_le_of_lt _ dropped
    exact Finset.card_le_card (fun _ used => List.mem_toFinset.mpr (norm_vars (List.mem_toFinset.mp used)))
  · simpa [CNF.numVars,vars_cons,vars_nil] using Nat.zero_lt_of_lt dropped

private theorem opposite_renamed_wire {f : Formula} {u v : Nat}
    (ok : consistent f = true) (used : (u,v,false) ∈ edges f) :
    rename (assignment f) (v,false) = PropagationRepair.opposite (rename (assignment f) (u,true)) := by
  have names := HornPair.same_representative used (edges_live used).1
  have xorZero : (signedValue false (assignment f u).2 ^^ signedValue false (assignment f v).2) = false :=
    restore_edges ok (fun _ => false) (u,v,false) used
  have flips : (assignment f u).2 = (assignment f v).2 := by
    rw [xor_offsets] at xorZero
    generalize (assignment f u).2 = left at xorZero ⊢
    generalize (assignment f v).2 = right at xorZero ⊢
    cases left <;> cases right <;> simp_all
  change ((assignment f v).1,signedValue false (assignment f v).2) =
    ((assignment f u).1,!(signedValue true (assignment f u).2))
  apply Prod.ext
  · exact names.symm
  · change signedValue false (assignment f v).2 = !(signedValue true (assignment f u).2)
    rw [flips]
    cases (assignment f v).2 <;> rfl

theorem wire_disappears {f : Formula} {u v z : Nat}
    (ok : consistent f = true) (used : (u,v,false) ∈ edges f) : rewrite (assignment f) (wire u v z) = [] := by
  have mate := opposite_renamed_wire ok used
  have row (s : Bool) : SignedPropagationSubstitution.tautology
      ([(u,true),(v,false),(z,s)].map (rename (assignment f))) = true := by
    apply List.any_eq_true.mpr
    refine ⟨rename (assignment f) (u,true),by simp, List.contains_iff_mem.mpr ?_⟩
    rw [← mate]
    simp
  apply List.filter_eq_nil_iff.mpr
  intro r listed hit
  obtain ⟨source,used,rfl⟩ := List.mem_map.mp listed
  simp only [wire,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl
  · rw [row true] at hit
    contradiction
  · rw [row false] at hit
    contradiction

private theorem rewrite_append (s : Nat → Nat × Bool) (f g : Formula) :
    rewrite s (f ++ g) = rewrite s f ++ rewrite s g := by simp [rewrite,List.filter_append]

theorem wired_compact_body (f : Formula) (ok : consistent (wired f) = true) :
    compact (wired f) = normalize (rewrite (assignment (wired f)) (f.relabel port)) := by
  let s := assignment (wired f)
  have headInside : wire 0 1 2 ⊆ wired f := fun _ used => List.mem_append_left _ used
  have noHeader : rewrite s header = [] := wire_disappears ok (wire_edge (by decide) headInside)
  have noFan (x : Nat) (live : x ∈ f.distinctVars) : rewrite s (links x) = [] := by
    rw [links,rewrite_append,wire_disappears ok (wire_edge (by decide) (fan_to_anchor live)),
      wire_disappears ok (wire_edge (by unfold port copy; omega) (anchor_to_fan live)),List.nil_append]
  have shells : rewrite s (f.distinctVars.flatMap links) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r named keep
    obtain ⟨c,raw,rfl⟩ := List.mem_map.mp named
    obtain ⟨v,live,body⟩ := List.mem_flatMap.mp raw
    have survives : c.map (rename s) ∈ rewrite s (links v) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem body,keep⟩
    exact List.not_mem_nil (noFan v live ▸ survives)
  change normalize (rewrite s (header ++ (f.relabel port ++ f.distinctVars.flatMap links))) = _
  rw [rewrite_append,rewrite_append,noHeader,shells,List.nil_append,List.append_nil]

#print axioms restore_edges
#print axioms compact_projects
#print axioms prepare_projects
#print axioms prepare_sat
#print axioms prepare_strict
#print axioms wire_disappears
#print axioms wired_compact_body

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient
