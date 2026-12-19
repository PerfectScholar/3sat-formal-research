
import ResidualChainResourceGeometry
import ResidualConflictTransversal

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets

open Cslib.Logic.PL
open ConflictTransversal (Vertex HasTransversal Meets Independent Adjacent block block_iff actual edge_iff)

set_option maxHeartbeats 1000000

def lengths (f : CNF Nat) : Lengths := f.map List.length

def flag (i j : Nat) : Nat := 2 * Nat.pair i j

def ticket (i j : Nat) : Nat := 2 * Nat.pair i j + 1

def ticketName (p : Vertex) : Nat := ticket p.1 p.2

theorem ticketName_injective : Function.Injective ticketName := by
  rintro ⟨i,j⟩ ⟨a,b⟩ eq
  have paired : Nat.pair i j = Nat.pair a b := by simp only [ticketName,ticket] at eq; omega
  simpa only [Nat.unpair_pair] using congrArg Nat.unpair paired

def denial (e : Vertex × Vertex) : Clause Nat :=
  [(ticketName e.1,false),(ticketName e.2,false)]

def pairs (f : CNF Nat) : CNF Nat := (ConflictTransversal.encode f).2.map denial

def compact (f : CNF Nat) : CNF Nat := formula (lengths f) flag ticket (pairs f)

theorem distinct_names (f : CNF Nat) : DistinctNames (lengths f) flag ticket := by
  constructor
  · intro i _ j _ a _ b _ eq
    have paired : Nat.pair i j = Nat.pair a b := by unfold flag at eq; omega
    have coords : (i,j) = (a,b) := by simpa only [Nat.unpair_pair] using congrArg Nat.unpair paired
    exact ⟨congrArg Prod.fst coords,congrArg Prod.snd coords⟩
  · intro i _ j _ a _ b _ eq
    have coords : (i,j) = (a,b) := ticketName_injective eq
    exact ⟨congrArg Prod.fst coords,congrArg Prod.snd coords⟩
  · intro i _ j _ a _ b _ eq
    unfold flag ticket at eq
    omega

theorem widths {f : CNF Nat} {i : Nat} (hi : i < f.length) :
    Width (lengths f) i = f[i].length := by
  change (lengths f).getD i 0 = f[i].length
  rw [List.getD_eq_getElem _ _ (by simpa only [lengths,List.length_map] using hi)]
  simp only [lengths,List.getElem_map]

theorem actual_bounds {f : CNF Nat} {v : Vertex} {l : Literal Nat} (yes : actual f v = some l) :
    ∃ _ : v.1 < f.length, v.2 < Width (lengths f) v.1 := by
  cases row : f[v.1]? with
  | none => simp [actual,row] at yes
  | some r =>
    have atSlot : r[v.2]? = some l := by simpa [actual,row] using yes
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp row
    exact ⟨hi,by rw [widths hi,eq]; exact (List.getElem?_eq_some_iff.mp atSlot).1⟩

theorem loop_free {f : CNF Nat} {v : Vertex} : (v,v) ∉ (ConflictTransversal.encode f).2 := by
  intro loop
  obtain ⟨l,m,hv,hv',pos,neg,_⟩ := edge_iff.mp loop
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  simp [pos] at neg

theorem pair_rows (f : CNF Nat) : PairRows (lengths f) ticket (pairs f) := by
  intro r inPairs
  obtain ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,used,rfl⟩ := List.mem_map.mp inPairs
  obtain ⟨l,m,left,right,_,_,_⟩ := edge_iff.mp used
  obtain ⟨hi,hj⟩ := actual_bounds left
  obtain ⟨ha,hb⟩ := actual_bounds right
  have split : i ≠ a ∨ j ≠ b := by
    by_cases same : i = a
    · right
      intro eq
      subst a
      subst b
      exact loop_free used
    · exact .inl same
  exact ⟨i,by simpa [lengths] using hi,j,hj,a,by simpa [lengths] using ha,b,hb,split,rfl⟩

private theorem denial_mem {f : CNF Nat} {v w : Vertex} :
    denial (v,w) ∈ compact f ↔ (v,w) ∈ (ConflictTransversal.encode f).2 := by
  constructor
  · intro used
    rcases List.mem_append.mp used with prior | hit
    · rcases List.mem_append.mp prior with ends | rows
      · rcases List.mem_append.mp ends with first | last
        · obtain ⟨i,_,eq⟩ := List.mem_map.mp first
          have len := congrArg List.length eq
          simp [denial] at len
        · obtain ⟨i,_,eq⟩ := List.mem_map.mp last
          have len := congrArg List.length eq
          simp [denial] at len
      · obtain ⟨e,_,eq⟩ := List.mem_map.mp rows
        have len := congrArg List.length eq
        simp [denial,sourceClause] at len
    · obtain ⟨⟨x,y⟩,edge,eq⟩ := List.mem_map.mp hit
      simp only [denial,List.cons.injEq,Prod.mk.injEq,and_true] at eq
      obtain rfl := ticketName_injective eq.1
      obtain rfl := ticketName_injective eq.2
      exact edge
  · intro edge
    exact List.mem_append_right _ (List.mem_map_of_mem edge)

theorem clash_exact (f : CNF Nat) (v w : Vertex) :
    clash (compact f) (ticketName v) (ticketName w) = true ↔ Adjacent (ConflictTransversal.encode f).2 v w := by
  change ((compact f).contains (denial (v,w)) || (compact f).contains (denial (w,v))) = true ↔ _
  simp only [Bool.or_eq_true,List.contains_iff_mem,denial_mem,Adjacent]

def clear (pick : Vertex → Bool) (i j : Nat) : Bool :=
  !((List.range j).any fun k => pick (i,k))

def restore (pick : Vertex → Bool) (n : Nat) : Bool :=
  let p := (n / 2).unpair
  if n % 2 = 0 then clear pick p.1 p.2 else pick p

theorem restore_flag (pick : Vertex → Bool) (i j : Nat) :
    restore pick (flag i j) = clear pick i j := by
  have div : flag i j / 2 = Nat.pair i j := by unfold flag; omega
  have bit : flag i j % 2 = 0 := by unfold flag; omega
  simp only [restore,ite_eq_left bit,div,Nat.unpair_pair]

theorem restore_ticket (pick : Vertex → Bool) (v : Vertex) :
    restore pick (ticketName v) = pick v := by
  have div : ticketName v / 2 = Nat.pair v.1 v.2 := by unfold ticketName ticket; omega
  have bit : ticketName v % 2 ≠ 0 := by unfold ticketName ticket; omega
  simp only [restore,ite_eq_right bit,div,Nat.unpair_pair,Prod.eta]

private theorem clear_step (pick : Vertex → Bool) (i j : Nat) :
    clear pick i (j+1) = (clear pick i j && !pick (i,j)) := by
  simp only [clear,List.range_succ,List.any_append,List.any_cons,List.any_nil,Bool.or_false,Bool.not_or]

theorem extracts {f : CNF Nat} {a : Nat → Bool} (model : (compact f).eval a = true) :
    Meets (fun v => a (ticketName v)) (ConflictTransversal.encode f).1 ∧
      Independent (fun v => a (ticketName v)) (ConflictTransversal.encode f).2 := by
  constructor
  · intro B used
    obtain ⟨⟨r,i⟩,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨hi,read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hr)
    have index : i < (lengths f).length := by simpa [lengths] using hi
    have offered : menu (lengths f) ticket i ∈ demands (compact f) := by
      rw [compact,form_demands (distinct_names _) (pair_rows _)]
      exact List.mem_map_of_mem (List.mem_range.mpr index)
    obtain ⟨x,hx,on⟩ := demands_sound model _ offered
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    have short : j < r.length := by simpa only [widths hi,read] using List.mem_range.mp hj
    exact ⟨(i,j),block_iff.mpr ⟨rfl,short⟩,on⟩
  · intro e he on
    have sat := (CNF.eval_eq_true_iff ..).mp model _ (denial_mem.mpr he)
    simp [denial,Clause.eval_cons,Literal.eval,on] at sat
    exact sat

theorem restores {f : CNF Nat} {pick : Vertex → Bool}
    (meets : Meets pick (ConflictTransversal.encode f).1)
    (indep : Independent pick (ConflictTransversal.encode f).2) :
    (compact f).eval (restore pick) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with prior | deny
  · rcases List.mem_append.mp prior with ends | rows
    · rcases List.mem_append.mp ends with first | last
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
        simp [Clause.eval_cons,Literal.eval,restore_flag,clear]
      · obtain ⟨i,seen,rfl⟩ := List.mem_map.mp last
        have hi : i < f.length := by simpa [lengths] using List.mem_range.mp seen
        have atRow : (f[i],i) ∈ f.zipIdx :=
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
        have inBlocks : block (f[i],i) ∈ (ConflictTransversal.encode f).1 := List.mem_map_of_mem atRow
        obtain ⟨⟨u,j⟩,seat,yes⟩ := meets _ inBlocks
        obtain ⟨eq,hj⟩ := block_iff.mp seat
        change u = i at eq
        subst u
        have somePick : ((List.range (Width (lengths f) i)).any (fun k => pick (i,k))) = true :=
          List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by rw [widths hi]; exact hj),yes⟩
        simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,restore_flag,clear,somePick]
        rfl
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp rows
      obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin he
      have on := restore_ticket pick (i,j)
      change restore pick (ticket i j) = pick (i,j) at on
      simp only [sourceClause,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,restore_flag,on,clear_step]
      cases clear pick i j <;> cases pick (i,j) <;> decide
  · obtain ⟨⟨v,w⟩,he,rfl⟩ := List.mem_map.mp deny
    by_cases yes : pick v = true
    · have no := indep (v,w) he yes
      simp [denial,Clause.eval_cons,Literal.eval,restore_ticket,yes,no]
    · have no : pick v = false := Bool.eq_false_iff.mpr yes
      simp [denial,Clause.eval_cons,Literal.eval,restore_ticket,no]

theorem compact_transversal (f : CNF Nat) :
    (compact f).Satisfiable ↔ HasTransversal (ConflictTransversal.encode f) := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,extracts model⟩
  · rintro ⟨pick,meets,indep⟩
    exact ⟨restore pick,restores meets indep⟩

theorem compact_sat (f : CNF Nat) : (compact f).Satisfiable ↔ f.Satisfiable :=
  (compact_transversal f).trans (ConflictTransversal.encode_exact f)

#print axioms distinct_names
#print axioms pair_rows
#print axioms clash_exact
#print axioms restores
#print axioms compact_sat

end CanonicalResidual.ChainMatching.Resource.PrivateTickets
