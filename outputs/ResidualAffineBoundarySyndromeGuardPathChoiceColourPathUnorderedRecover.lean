import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathUnorderedPorts

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered

open Cslib.Logic.PL
open ColourApexFold (Edge)
open ColourApexFold.ApexLift (bound below_bound)
open ColourApexFold.LargeGirthPadding (original_mem)
open ColourApexFold.SquareParityPadding (original)
open Cofactor (Assignment)

set_option maxHeartbeats 1300000
set_option maxRecDepth 4450

abbrev Prepared := List Nat × CNF Nat

def prepare (f : CNF Nat) : Prepared := (vertices f,OneMiddle.binaryPart f)

def sees (binary : CNF Nat) (limit atPort v : Nat) : Bool :=
  decide (v < limit) && readsAdjacent binary atPort v

def oldAt (p : Prepared) (limit atPort : Nat) : Nat :=
  (p.1.find? (sees p.2 limit atPort)).getD 0

def readEdge (p : Prepared) (limit i : Nat) : Edge :=
  (oldAt p limit (probe limit i true),oldAt p limit (probe limit i false))

def edgesAt (p : Prepared) (limit : Nat) : List Edge :=
  (List.range (p.2.length / stride)).map (readEdge p limit)

def bankAt (p : Prepared) (limit : Nat) : Bank := decodeBank (edgesAt p limit)

theorem read_port_exact {f : CNF Nat} {bs : Bank} (order : Reordered f (rawBank bs))
    (i : Nat) (inside : i < (edges bs).length) (left : Bool) :
    oldAt (prepare f) (bound (graph bs)) (probe (bound (graph bs)) i left) =
      endpoint (original (graph bs) i) left := by
  let limit := bound (graph bs)
  let loc := probe limit i left
  let wanted := endpoint (original (graph bs) i) left
  have high : limit ≤ loc := by unfold loc probe; omega
  have source := scope bs _ (original_mem (g := graph bs) inside)
  have present : wanted ∈ (graph bs).1 := by
    cases left
    · exact source.2
    · exact source.1
  have lower : wanted < limit := below_bound present
  have lookup (v : Nat) (low : v < limit) :
      readsAdjacent (OneMiddle.binaryPart f) loc v = true ↔ v = wanted :=
    (readsAdjacent_exact (g := hardGraph bs) order (fun same => by omega)).trans
      (old_neighbour_exact bs i inside left v low)
  have needed : wanted ∈ vertices f := reordered_vertex order (old_names present)
  have passes : sees (OneMiddle.binaryPart f) limit loc wanted = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true lower,(lookup wanted lower).mpr rfl⟩
  change ((vertices f).find? (sees (OneMiddle.binaryPart f) limit loc)).getD 0 = wanted
  cases result : (vertices f).find? (sees (OneMiddle.binaryPart f) limit loc)
  · exact ((List.find?_eq_none.mp result _ needed) passes).elim
  · rename_i found
    have foundPasses : sees (OneMiddle.binaryPart f) limit loc found = true := List.find?_some result
    obtain ⟨fits,near⟩ := Bool.and_eq_true_iff.mp foundPasses
    exact (lookup found (of_decide_eq_true fits)).mp near

theorem edgesAt_exact {f : CNF Nat} {bs : Bank} (order : Reordered f (rawBank bs)) :
    edgesAt (prepare f) (bound (graph bs)) = edges bs := by
  have length : (prepare f).2.length = stride*(edges bs).length :=
    (reordered_binary_length order).trans (rawBank_binary_length bs)
  have positive : 0 < stride := by unfold stride; omega
  rw [edgesAt,length,Nat.mul_div_cancel_left _ positive]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.getElem_map,List.getElem_range,readEdge]
    have eq : original (graph bs) i = (edges bs)[i] := List.getD_eq_getElem _ _ hi
    rw [read_port_exact order i hi true,read_port_exact order i hi false,eq]
    rfl

theorem bankAt_exact {f : CNF Nat} {bs : Bank} (order : Reordered f (rawBank bs)) :
    bankAt (prepare f) (bound (graph bs)) = bs := by
  rw [bankAt,edgesAt_exact order,decodeBank_exact]

def tryLimit (f : CNF Nat) (p : Prepared) (v : Nat) : List Bank :=
  let bank := bankAt p (v+1)
  if sameSupport (f,rawBank bank) then [bank] else []

def candidates (f : CNF Nat) : List Bank :=
  let p := prepare f
  p.1.flatMap (tryLimit f p)

theorem candidate_certified {f : CNF Nat} {bs : Bank} (listed : bs ∈ candidates f) :
    sameSupport (f,rawBank bs) = true := by
  obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp listed
  simp only [tryLimit] at hit
  split at hit
  · obtain rfl := List.mem_singleton.mp hit
    assumption
  · simp at hit

theorem reordered_candidate {f : CNF Nat} {bs : Bank} (order : Reordered f (rawBank bs)) :
    bs ∈ candidates f := by
  obtain ⟨v,listed,limit⟩ := bound_source bs
  have seen := reordered_vertex order (old_names listed)
  have eq := limit ▸ bankAt_exact order
  exact List.mem_flatMap.mpr ⟨v,seen,by simp [tryLimit,eq,reordered_matches order]⟩

theorem candidate_projection {f : CNF Nat} {bs : Bank} (listed : bs ∈ candidates f) (a : Assignment) :
    (∃ model : Assignment,f.eval model = true ∧ Designated bs a model) ↔ Holds ([],bs) a := by
  have eq := matches_eval (candidate_certified listed)
  exact (exists_congr (fun b => and_congr (by rw [eq b]) Iff.rfl)).trans (raw_pointwise bs a)

def attempt (f : CNF Nat) : Option Bool :=
  (candidates f).findSome? (fun bs => Symbolic.attempt ([],bs))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨bs,inPool,answer⟩ := List.exists_of_findSome?_eq_some hit
  exact (Symbolic.attempt_exact answer).trans ((raw_exact bs).symm.trans (matches_sat (candidate_certified inPool)).symm)

theorem reordered_retains {f : CNF Nat} {bs : Bank} {b : Bool} (order : Reordered f (rawBank bs))
    (old : Symbolic.attempt ([],bs) = some b) : attempt f = some b := by
  cases got : attempt f with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp got bs (reordered_candidate order)
    simp [absent] at old
  | some answer =>
    have prior := (Symbolic.attempt_exact old).trans ((raw_exact bs).symm.trans (matches_sat (reordered_matches order)).symm)
    exact congrArg some (Bool.eq_iff_iff.mpr ((attempt_exact got).trans prior.symm))

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered
