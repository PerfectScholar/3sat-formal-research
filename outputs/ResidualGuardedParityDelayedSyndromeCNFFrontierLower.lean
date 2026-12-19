import ResidualGuardedParityDelayedSyndromeCNFFrontier
import Mathlib.Data.Fintype.Card

/-! Complete pair co-occurrence forces a large interface in every clause order. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL
open Cofactor (Assignment)
open GuardedCoreProjection (interface mem_interface)
open TernaryTable (Table assignment)

def PairCooccurs (f : CNF Nat) (names : Finset Nat) : Prop :=
  ∀ u ∈ names, ∀ v ∈ names, u ≠ v →
    ∃ row ∈ f, u ∈ row.map Prod.fst ∧ v ∈ row.map Prod.fst

def ExtendsAll (f : CNF Nat) (names : Finset Nat) : Prop :=
  ∀ a : Assignment, ∃ b : Assignment, f.eval b = true ∧ ∀ v ∈ names, b v = a v

private theorem name_of_row {f : CNF Nat} {r : Clause Nat} {v : Nat}
    (hr : r ∈ f) (hv : v ∈ r.map Prod.fst) : v ∈ f.vars := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩

private theorem first_loss (f : CNF Nat) {names : Finset Nat} (positive : names.Nonempty)
    (live : ∀ v ∈ names, v ∈ f.vars) :
    ∃ earlier : CNF Nat, ∃ row : Clause Nat, ∃ right : CNF Nat,
      f = earlier ++ row :: right ∧ (∀ v ∈ names, v ∈ CNF.vars (row :: right)) ∧
        ∃ u ∈ names, u ∉ right.vars := by
  classical
  induction f with
  | nil =>
    obtain ⟨v,hv⟩ := positive
    simpa [CNF.vars] using live v hv
  | cons row right ih =>
    by_cases stays : ∀ v ∈ names, v ∈ CNF.vars right
    · obtain ⟨before,c,after,eq,old,loss⟩ := ih stays
      exact ⟨row :: before,c,after,congrArg (List.cons row) eq,old,loss⟩
    · push Not at stays
      exact ⟨[],row,right,rfl,live,stays⟩

theorem cooccurrence_cut {f : CNF Nat} {names : Finset Nat} {k : Nat}
    (nonempty : names.Nonempty) (used : ∀ v ∈ names, v ∈ f.vars)
    (pairs : PairCooccurs f names)
    (small : ∀ c ∈ f, (names ∩ (c.map Prod.fst).toFinset).card ≤ k) :
    ∃ left right : CNF Nat, ∃ openNames : Finset Nat, f = left ++ right ∧
      (∀ v ∈ openNames, v ∈ names ∧ v ∈ interface left right) ∧ names.card - k ≤ openNames.card := by
  obtain ⟨before,last,right,split,wasOpen,u,hu,closed⟩ := first_loss f nonempty used
  let left := before ++ [last]
  have whole : f = left ++ right := by simpa [left,List.append_assoc] using split
  let openNames := names.filter (· ∈ right.vars)
  let closedNames := names.filter (· ∉ right.vars)
  have justClosed : closedNames ⊆ names ∩ (last.map Prod.fst).toFinset := by
    intro v hv
    obtain ⟨inNames,off⟩ := Finset.mem_filter.mp hv
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp (wasOpen v inNames)
    rcases List.mem_cons.mp hc with rfl | later
    · exact Finset.mem_inter.mpr ⟨inNames,List.mem_toFinset.mpr (List.mem_map_of_mem hl)⟩
    · exact (off (CNF.mem_vars.mpr ⟨c,later,b,hl⟩)).elim
  have lastUsed : last ∈ f := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  have closedCount := (Finset.card_le_card justClosed).trans (small last lastUsed)
  have count : openNames.card + closedNames.card = names.card :=
    Finset.card_filter_add_card_filter_not (s := names) (· ∈ right.vars)
  refine ⟨left,right,openNames,whole,?_,by omega⟩
  intro v hv
  obtain ⟨inNames,inRight⟩ := Finset.mem_filter.mp hv
  have different : u ≠ v := fun eq => closed (eq ▸ inRight)
  obtain ⟨row,hr,first,second⟩ := pairs u hu v inNames different
  have inLeft : row ∈ left := by
    rw [whole] at hr
    exact (List.mem_append.mp hr).resolve_right (fun here => closed (name_of_row here first))
  exact ⟨inNames,(mem_interface left right v).mpr ⟨name_of_row inLeft second,inRight⟩⟩

inductive Reach (f : CNF Nat) : CNF Nat → CNF Nat → Table → Prop where
  | init : Reach f [] f [[]]
  | next {left : CNF Nat} {row : Clause Nat} {right : CNF Nat} {states : Table} :
      Reach f left (row :: right) states →
        Reach f (left ++ [row]) right (advance left row right states)

theorem Reach.exact {f left right : CNF Nat} {states : Table} (h : Reach f left right states) :
    Exact left right states := by
  induction h with
  | init => intro s; simp [project,interface,CNF.vars]
  | next _ ih => exact advance_exact ih

private theorem reach_append {f : CNF Nat} (middle right : CNF Nat) {left : CNF Nat} {s : Table}
    (atStart : Reach f left (middle ++ right) s) :
    ∃ t, Reach f (left ++ middle) right t := by
  induction middle generalizing left s with
  | nil => exact ⟨s,by simpa using atStart⟩
  | cons row rest ih =>
    obtain ⟨t,next⟩ := ih (Reach.next atStart)
    exact ⟨t,by simpa only [List.append_assoc,List.singleton_append] using next⟩

theorem reach_split {f left right : CNF Nat} (split : f = left ++ right) :
    ∃ s, Reach f left right s := by
  have start : Reach f [] (left ++ right) [[]] := split ▸ Reach.init
  simpa using reach_append left right start

theorem exact_table_lower {left right : CNF Nat} {s : Table} {names : Finset Nat}
    (openNames : ∀ v ∈ names, v ∈ interface left right)
    (realisable : ExtendsAll left names) (exactStates : Exact left right s) :
    2^names.card ≤ s.length := by
  classical
  have models (bits : (↑names : Type) → Bool) :
      ∃ a : Assignment, left.eval a = true ∧ ∀ v : (↑names : Type), a v = bits v := by
    let env : Assignment := fun v => if h : v ∈ names then bits ⟨v,h⟩ else false
    obtain ⟨a,ok,same⟩ := realisable env
    exact ⟨a,ok,fun v => by simpa only [env,dite_eq_left v.property] using same v v.property⟩
  choose model sat reads using models
  let state (bits : (↑names : Type) → Bool) : ↑s.toFinset :=
    ⟨project (interface left right) (model bits),
      List.mem_toFinset.mpr ((exactStates _).mpr ⟨model bits,sat bits,rfl⟩)⟩
  have injective : Function.Injective state := by
    intro a b eq
    funext v
    have same := congrArg (fun s : ↑s.toFinset => assignment s.val v.val) eq
    change assignment (project (interface left right) (model a)) v =
      assignment (project (interface left right) (model b)) v at same
    rw [project_agrees (openNames v v.property),project_agrees (openNames v v.property),reads,reads] at same
    exact same
  have size := Fintype.card_le_of_injective state injective
  have lower : 2^names.card ≤ s.toFinset.card := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using size
  exact lower.trans (List.toFinset_card_le s)

theorem cooccurrence_table_lower {f : CNF Nat} {names : Finset Nat} {k : Nat}
    (nonempty : names.Nonempty) (used : ∀ v ∈ names, v ∈ f.vars)
    (pairs : PairCooccurs f names)
    (small : ∀ c ∈ f, (names ∩ (c.map Prod.fst).toFinset).card ≤ k)
    (realisable : ExtendsAll f names) :
    ∃ left right : CNF Nat, ∃ s : Table, f = left ++ right ∧ Reach f left right s ∧
      names.card - k ≤ (interface left right).length ∧ 2^(names.card-k) ≤ s.length := by
  obtain ⟨left,right,S,split,inScope,size⟩ := cooccurrence_cut nonempty used pairs small
  obtain ⟨s,reached⟩ := reach_split split
  have crossing : S ⊆ (interface left right).toFinset :=
    fun v hv => List.mem_toFinset.mpr (inScope v hv).2
  have assignable : ExtendsAll left S := by
    intro a
    obtain ⟨b,ok,agree⟩ := realisable a
    have onLeft : left.eval b = true := by
      rw [split,CNF.eval_append,Bool.and_eq_true] at ok
      exact ok.1
    exact ⟨b,onLeft,fun v hv => agree v (inScope v hv).1⟩
  refine ⟨left,right,s,split,reached,?_,?_⟩
  · exact size.trans ((Finset.card_le_card crossing).trans (List.toFinset_card_le _))
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) size).trans
      (exact_table_lower (fun v hv => (inScope v hv).2) assignable reached.exact)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.cooccurrence_table_lower
