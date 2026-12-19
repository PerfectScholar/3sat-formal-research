
import ResidualChainPrivateOccurrenceNative
import ResidualChainPrivateOccurrenceBoundary

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Vertex actual edge_iff)
open ConflictTransversal.ClassRelaxation.SeparateRows (spread split part oldPart original wire)

set_option maxHeartbeats 1600000

private theorem part_names (r : Clause Nat) (slot : Nat) :
    (part r slot).map Prod.fst = [] ∨ ∃ x, (part r slot).map Prod.fst = [x] ∧ x % 2 = 0 := by
  let names := (part r slot).map Prod.fst
  have atMost : names.length ≤ 1 := by simp [names,part,oldPart,List.length_take]
  cases view : names with
  | nil => exact .inl view
  | cons x xs =>
    have empty : xs = [] := by simpa [view] using atMost
    subst xs
    have used : x ∈ names := view.symm ▸ List.mem_cons_self
    obtain ⟨l,hl,atX⟩ := List.mem_map.mp used
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
    exact .inr ⟨x,view,by rw [← atX]; simp [original]⟩

theorem spread_row_distinct (g : CNF Nat) (r : Clause Nat) (used : r ∈ spread g) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨⟨row,i⟩,_,found⟩ := List.mem_flatMap.mp used
  have distinct : wire i 0 ≠ wire i 1 := by unfold wire; omega
  have different (x j : Nat) (even : x % 2 = 0) : x ≠ wire i j := by
    intro eq
    rw [eq] at even
    unfold wire at even
    omega
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · rcases part_names row 0 with h | ⟨x,h,even⟩
    · simp [List.map_append,h]
    · simp [List.map_append,h,different x 0 even]
  · rcases part_names row 1 with h | ⟨x,h,even⟩
    · simp [List.map_append,h,distinct]
    · simp [List.map_append,h,distinct,(different x 0 even).symm,different x 1 even]
  · rcases part_names row 2 with h | ⟨x,h,even⟩
    · simp [h]
    · simp [h,(different x 1 even).symm]

theorem opposite_uses_distinct_rows {g : CNF Nat} {v w : Vertex}
    (conflict : (v,w) ∈ (ConflictTransversal.encode (spread g)).2) : v.1 ≠ w.1 := by
  intro sameRow
  obtain ⟨l,m,hv,hw,_,_,names⟩ := edge_iff.mp conflict
  have left : ((spread g)[v.1]?).bind (fun r => r[v.2]?) = some l := hv
  have right : ((spread g)[v.1]?).bind (fun r => r[w.2]?) = some m := by
    simpa only [actual,← sameRow] using hw
  cases thisRow : (spread g)[v.1]? with
  | none => simp [thisRow] at left
  | some r =>
    have posA : r[v.2]? = some l := by simpa only [thisRow,Option.bind_some] using left
    have posB : r[w.2]? = some m := by simpa only [thisRow,Option.bind_some] using right
    obtain ⟨hA,eqA⟩ := List.getElem?_eq_some_iff.mp posA
    obtain ⟨hB,eqB⟩ := List.getElem?_eq_some_iff.mp posB
    have distinct := spread_row_distinct g r (List.mem_of_getElem? thisRow)
    have sameSlot : v.2 = w.2 :=
      distinct.getElem_inj_iff.mp (by simpa only [List.getElem_map,eqA,eqB] using names :
        (r.map Prod.fst)[v.2]'(by simpa using hA) = (r.map Prod.fst)[w.2]'(by simpa using hB))
    obtain rfl := Prod.ext sameRow sameSlot
    exact loop_free conflict

def CrossRows (tickets : Names) (rows : CNF Nat) : Prop :=
  ∀ r ∈ rows, ∃ i j a b, i ≠ a ∧ r = [(tickets i j,false),(tickets a b,false)]

def Shape (raw : CNF Nat) : Prop :=
  ∃ sizes flags tickets pairRows, raw = formula sizes flags tickets pairRows ∧
    DistinctNames sizes flags tickets ∧ PairRows sizes tickets pairRows ∧ CrossRows tickets pairRows ∧
    (∀ i < sizes.length, 0 < Width sizes i ∧ Width sizes i ≤ 3) ∧ TicketComponents raw 3

theorem reduce_shape (f : CNF Nat) : Shape (reduce f) := by
  let g := source f
  refine ⟨lengths g,flag,ticket,pairs g,rfl,distinct_names g,pair_rows g,?_,?_,
    compact_components g (source_occurrences f)⟩
  · intro r hr
    obtain ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,hit,rfl⟩ := List.mem_map.mp hr
    exact ⟨i,j,a,b,opposite_uses_distinct_rows hit,rfl⟩
  · intro i h
    have inside : i < g.length := by simpa [lengths] using h
    rw [widths inside]
    exact ⟨source_nonempty f _ (List.getElem_mem inside),source_width f _ (List.getElem_mem inside)⟩

def Decision : Set (CNF Nat) := {f | Shape f ∧ f.Satisfiable}

theorem decision_hard : NPHard encCNF Decision := by
  apply ThreeSAT_npHard.trans
  refine ⟨reduce,reduce_poly,fun f => ?_⟩
  exact (reduce_sat f).symm.trans ⟨fun h => ⟨reduce_shape f,h⟩,And.right⟩

theorem P_eq_NP_of_sparse_private_decider (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (exactOn : ∀ f, Shape f → (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨ask ∘ reduce,native.comp reduce_poly,fun f => ?_⟩
  exact ((exactOn _ (reduce_shape f)).trans (reduce_sat f)).symm

#print axioms spread_row_distinct
#print axioms opposite_uses_distinct_rows
#print axioms reduce_shape
#print axioms decision_hard
#print axioms P_eq_NP_of_sparse_private_decider

end CanonicalResidual.ChainMatching.Resource.PrivateTickets
