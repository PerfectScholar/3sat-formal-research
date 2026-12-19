import ResidualChainMatchingFamily
import CslibFrontier.Logics.Propositional.Pigeonhole.Extension

namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL

set_option maxHeartbeats 500000

def flagName {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) (i j : Nat) : Nat :=
  if hi : i < m then
    if hj : j < n+1 then label (.inr (⟨i,hi⟩,⟨j,hj⟩)) else 0
  else 0

def ticketName {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) (i j : Nat) : Nat :=
  if hi : i < m then
    if hj : j < n then label (.inl (⟨i,hi⟩,⟨j,hj⟩)) else 0
  else 0

private theorem flag_at {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) (i : Fin m) (j : Fin (n+1)) :
    flagName label i.val j.val = label (.inr (i,j)) := by
  simp [flagName,i.isLt,j.isLt]

private theorem ticket_at {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) (i : Fin m) (j : Fin n) :
    ticketName label i.val j.val = label (.inl (i,j)) := by
  simp [ticketName,i.isLt,j.isLt]

theorem flag_distinct {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    DistinctCarrier m n (flagName label) := by
  intro i hi j hj i' hi' j' hj' eq
  have lj : j < n+1 := by omega
  have rj : j' < n+1 := by omega
  simp only [flagName,dite_eq_left hi,dite_eq_left hi',dite_eq_left lj,dite_eq_left rj,Function.Embedding.apply_eq_iff_eq,
    Sum.inr.injEq,Prod.mk.injEq,Fin.mk.injEq] at eq
  exact eq

private theorem value_range (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem map_range {A : Type} {n : Nat} {f : Nat → A} {g : Fin n → A}
    (agree : ∀ i : Fin n,f i.val = g i) : (List.range n).map f = (List.finRange n).map g := by
  rw [← value_range n,List.map_map]
  exact List.map_congr_left (fun i _ => agree i)

private theorem flat_range {A : Type} {n : Nat} {f : Nat → List A} {g : Fin n → List A}
    (agree : ∀ i : Fin n,f i.val = g i) : (List.range n).flatMap f = (List.finRange n).flatMap g := by
  rw [← value_range n,List.flatMap_map]
  exact List.flatMap_congr (fun i _ => agree i)

private theorem start_rows {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    (List.range m).map (fun i => [(flagName label i 0,true)]) =
      (List.finRange m).map (fun i => (CNF.phpStartClause n i).relabel label) := by
  apply map_range
  intro i
  rw [show (0 : Nat) = (0 : Fin (n+1)).val from rfl,flag_at]
  rfl

private theorem stop_rows {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    (List.range m).map (fun i => [(flagName label i n,false)]) =
      (List.finRange m).map (fun i => (CNF.phpStopClause n i).relabel label) := by
  apply map_range
  intro i
  have value := flag_at label i (Fin.last n)
  change flagName label i.val n = _ at value
  rw [value]
  rfl

private theorem step_rows {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    (steps m n (flagName label) (ticketName label)).map sourceClause =
      (List.finRange m).flatMap (fun i => (List.finRange n).map
        (fun j => (CNF.phpStepClause i j).relabel label)) := by
  simp only [steps,List.map_flatMap,List.map_map]
  apply flat_range
  intro i
  apply map_range
  intro j
  have first := flag_at label i j.castSucc
  have last := flag_at label i j.succ
  change flagName label i.val j.val = _ at first
  change flagName label i.val (j.val+1) = _ at last
  simp only [sourceClause,Function.comp_apply,first,ticket_at,last,CNF.phpStepClause,
    Clause.relabel,List.map_cons,List.map_nil,Prod.map,id]

private theorem collision_rows {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    collisions m n (ticketName label) =
      (List.finRange n).flatMap fun j => (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter (i < ·)).map fun i' => (CNF.phpExtHoleClause i i' j).relabel label := by
  unfold collisions
  apply flat_range
  intro j
  apply flat_range
  intro i
  rw [← value_range m,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro i' _
  simp only [Function.comp_apply,ticket_at]
  rfl

theorem family_eq_pigeonhole {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    family m n (flagName label) (ticketName label) = (CNF.pigeonholeExt m n).relabel label := by
  simp only [family,CNF.pigeonholeExt,CNF.relabel,List.map_append,List.map_flatMap,List.map_map,
    Function.comp_def,start_rows,stop_rows,step_rows,collision_rows]

theorem extended_pigeonhole_rejects {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) (crowded : n < m) :
    reject ((CNF.pigeonholeExt m n).relabel label) = true := by
  rw [← family_eq_pigeonhole label]
  exact family_rejects (flag_distinct label) crowded

theorem extended_pigeonhole_rejects_iff {m n : Nat} (label : CNF.PHPExtVar m n ↪ Nat) :
    reject ((CNF.pigeonholeExt m n).relabel label) = true ↔ n < m := by
  refine ⟨fun rejected => ?_,extended_pigeonhole_rejects label⟩
  by_contra! room
  have satisfiable := (CNF.satisfiable_relabel label.injective (CNF.pigeonholeExt m n)).mpr
    (CNF.satisfiable_pigeonholeExt_iff.mpr room)
  exact reject_sound rejected satisfiable

end CanonicalResidual.ChainMatching
