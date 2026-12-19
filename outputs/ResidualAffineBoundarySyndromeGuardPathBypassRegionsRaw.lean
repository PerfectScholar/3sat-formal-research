import ResidualAffineBoundarySyndromeGuardPathBypassRegionsNative
import ResidualAffineBoundarySyndromeGuardPathBypassRegionsFamily
import ResidualAffineBoundarySyndromeGuardPathBypassPairsRaw

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions.Raw

open Cslib.Logic.PL
open Factors.RawLadder (moveName relabelWire)
open BypassPairs.Raw (rail)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire valid decoded parse exterior)

set_option maxHeartbeats 900000
set_option maxRecDepth 4400

def rows (n : Nat) (pairs : List (Nat × Nat)) : CNF Nat :=
  pairs.map fun q => [(rail n q.1,false),(rail n q.2,true)]

def input (n : Nat) (indices : List Nat) (pairs : List (Nat × Nat)) : CNF Nat :=
  rows n pairs ++ BypassPairs.Raw.input n indices

def movedLinks (n : Nat) (pairs : List (Nat × Nat)) : List (Nat × Nat) :=
  pairs.map fun p => (2*n+p.1,2*n+p.2)

def physical (n : Nat) (indices : List Nat) (pairs : List (Nat × Nat)) : List Wire :=
  (links n (movedLinks n pairs) ++ BypassPairs.armWires n (BypassPairs.Raw.arms n indices)) ++ ladder n

theorem lead_eq (n : Nat) (indices : List Nat) (pairs : List (Nat × Nat)) :
    Factors.leadNames (input n indices pairs) = Factors.leadNames (Factors.RawLadder.input n) := by
  have empty {α : Type} (xs : List α) : xs.flatMap (fun _ => ([] : List Nat)) = [] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp [Factors.leadNames,input,rows,BypassPairs.Raw.input,BypassPairs.Raw.bypassRows,Factors.leadGuard,
    List.flatMap_append,List.flatMap_map,List.flatMap_assoc,empty]

private theorem same_scope {n : Nat} (positive : 0 < n) (indices : List Nat) (pairs : List (Nat × Nat)) (j : Nat) :
    (Factors.leadNames (input n indices pairs)).contains j =
      (BypassPairs.names (BypassPairs.Raw.input n indices)).contains j := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,lead_eq,BypassPairs.Raw.names_iff positive]

private theorem prior_parse {n : Nat} (positive : 0 < n) (indices : List Nat) (pairs : List (Nat × Nat)) (r : Clause Nat) :
    parse (Factors.leadNames (input n indices pairs)) r =
      parse (BypassPairs.names (BypassPairs.Raw.input n indices)) r := by
  unfold parse exterior CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior
  rw [List.filter_congr (fun l _ => same_scope positive indices pairs l.1),
    List.filter_congr (fun l _ => congrArg Bool.not (same_scope positive indices pairs l.1))]

private theorem hidden {n : Nat} (indices : List Nat) (pairs : List (Nat × Nat)) (i : Nat) :
    (Factors.leadNames (input n indices pairs)).contains (rail n i) = false := by
  apply Bool.eq_false_iff.mpr
  rw [lead_eq]
  intro listed
  obtain ⟨j,hj,b,e⟩ := Factors.RawLadder.lead_mem.mp (List.contains_iff_mem.mp listed)
  cases b <;> simp only [rail,moveName,layerLabel,Bool.toNat_false,Bool.toNat_true] at e <;> omega

private theorem link_parse (n : Nat) (indices : List Nat) (pairs : List (Nat × Nat)) (q : Nat × Nat) :
    parse (Factors.leadNames (input n indices pairs)) [(rail n q.1,false),(rail n q.2,true)] =
      some (none,(n+3+(2*n+q.1),n+3+(2*n+q.2))) := by
  have eq (i : Nat) : rail n i + 2 = n+3+(2*n+i) := by unfold rail; omega
  simp only [parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    hidden indices pairs q.1,hidden indices pairs q.2,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,← eq]
  rfl

theorem input_valid {n : Nat} (positive : 0 < n) (indices : List Nat) (pairs : List (Nat × Nat)) :
    valid (Factors.leadNames (input n indices pairs)) (input n indices pairs) = true := by
  apply List.all_eq_true.mpr
  intro r mem
  rcases List.mem_append.mp mem with newer | older
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp newer
    simp [link_parse n indices pairs q]
  · rw [prior_parse positive indices pairs r]
    exact List.all_eq_true.mp (BypassPairs.Raw.input_valid positive indices) r older

theorem decoded_physical {n : Nat} (positive : 0 < n) (indices : List Nat) (pairs : List (Nat × Nat)) :
    decoded (Factors.leadNames (input n indices pairs)) (input n indices pairs) =
      (physical n indices pairs).map (relabelWire (moveName n)) := by
  let ns := Factors.leadNames (input n indices pairs)
  have front : decoded ns (rows n pairs) = (links n (movedLinks n pairs)).map (relabelWire (moveName n)) := by
    have scan (segments : List (Nat × Nat)) : decoded ns (rows n segments) =
        (links n (movedLinks n segments)).map (relabelWire (moveName n)) := by
      induction segments with
      | nil => rfl
      | cons q rest ih =>
        have known : parse ns [(rail n q.1,false),(rail n q.2,true)] =
            some (none,(n+3+(2*n+q.1),n+3+(2*n+q.2))) := link_parse n indices pairs q
        change (parse ns [(rail n q.1,false),(rail n q.2,true)]).toList ++ decoded ns (rows n rest) =
          relabelWire (moveName n) (none,(n+3+(2*n+q.1),n+3+(2*n+q.2))) ::
            (links n (movedLinks n rest)).map (relabelWire (moveName n))
        rw [known,ih]
        rfl
    exact scan pairs
  have tail : decoded ns (BypassPairs.Raw.input n indices) =
      (BypassPairs.parallel n (BypassPairs.Raw.arms n indices)).map (relabelWire (moveName n)) := by
    rw [← BypassPairs.Raw.decoded_parallel positive indices]
    unfold decoded
    exact List.flatMap_congr (fun r _ => by rw [prior_parse positive indices pairs r])
  calc
    _ = decoded ns (rows n pairs) ++ decoded ns (BypassPairs.Raw.input n indices) := by
      change ((rows n pairs ++ BypassPairs.Raw.input n indices).flatMap (fun r => (parse ns r).toList)) = _
      exact List.flatMap_append
    _ = _ := by rw [front,tail]; simp [physical,BypassPairs.parallel,List.append_assoc]

theorem strip_relabel (name : Literal Nat → Literal Nat) (ws : List Wire) :
    (strip (ws.map (relabelWire name))).2 = ((strip ws).2).map (relabelWire name) := by
  have insideSame : insideWires (ws.map (relabelWire name)) =
      (insideWires ws).map (relabelWire name) := by
    simp only [insideWires,List.filter_map]
    rfl
  have weakSame : weak (ws.map (relabelWire name)) = weak ws := by
    simp [weak,insideSame,List.flatMap_map,reversePair,relabelWire]
    rfl
  have markedSame : marked (ws.map (relabelWire name)) = marked ws := by
    rw [marked,insideSame,List.filter_map,List.map_map]
    have filters : (insideWires ws).filter ((fun w => w.1.isSome) ∘ relabelWire name) =
        (insideWires ws).filter (fun w => w.1.isSome) := by
      apply List.filter_congr
      intro w _
      cases h : w.1 <;> simp [relabelWire,h]
    rw [filters]
    rfl
  have portSame : ports (ws.map (relabelWire name)) = ports ws := by
    simp [ports,weakSame,markedSame,Factors.vertices,List.flatMap_map,relabelWire]
  simp only [strip,portSame,BypassPairs.retained,List.filter_map]
  rfl

theorem input_solve_before_fallback {n : Nat} (positive : 0 < n) (indices : List Nat) (pairs : List (Nat × Nat))
    (width fallback : Nat) :
    ∃ b, attempt width 2 ([],input n indices pairs) = some b ∧
      solveCNF width 2 fallback (input n indices pairs) = some b := by
  let ns := Factors.leadNames (input n indices pairs)
  have scope : visible [] ns = ns := by
    change ns ++ [] = _
    exact List.append_nil _
  have hit : (solveAt 2 ([],input n indices pairs) ns).isSome = true := by
    have parsed : valid ns (input n indices pairs) = true := input_valid positive indices pairs
    have wired : decoded ns (input n indices pairs) =
        (physical n indices pairs).map (relabelWire (moveName n)) := decoded_physical positive indices pairs
    simp only [solveAt,scope,parsed,wired,ite_true]
    apply solveGraph_total (show AffineWidthTwo.replace [] = some (AffineWidthTwo.consequences []) from rfl)
    rw [strip_relabel]
    have original : (strip (physical n indices pairs)).2 = ladder n :=
      strip_separated positive (linked_extension n (BypassPairs.Raw.arms n indices) (movedLinks n pairs))
    rw [original]
    exact Factors.RawLadder.factor_relabel _ (Factors.ladder_factor_total n)
  have recognized := attempt_discovers (q := ([],input n indices pairs)) (width := width) List.mem_cons_self hit
  cases h : attempt width 2 ([],input n indices pairs) with
  | none => simp [h] at recognized
  | some b => exact ⟨b,rfl,by simp only [solveCNF,h,Option.orElse_some]⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions.Raw
