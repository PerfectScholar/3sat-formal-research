
import ResidualChainMatchingLayoutView
import ResidualChainMatchingModel

namespace CanonicalResidual.ChainMatching.Resource

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged layout flags flags_exact view_of_arrangement)

set_option maxHeartbeats 1700000

abbrev Lengths := List Nat
abbrev Width (sizes : Lengths) (i : Nat) := sizes.getD i 0

def edges (sizes : Lengths) (carrier ticket : Names) : List Edge :=
  (List.range sizes.length).flatMap fun i => (List.range (Width sizes i)).map fun j =>
    (carrier i j,ticket i j,carrier i (j+1))

def rooted (sizes : Lengths) (carrier : Names) : CNF Nat :=
  (List.range sizes.length).map fun i => [(carrier i 0,true)]

def stopped (sizes : Lengths) (carrier : Names) : CNF Nat :=
  (List.range sizes.length).map fun i => [(carrier i (Width sizes i),false)]

def formula (sizes : Lengths) (carrier ticket : Names) (pairs : CNF Nat) : CNF Nat :=
  (rooted sizes carrier ++ stopped sizes carrier) ++ (edges sizes carrier ticket).map sourceClause ++ pairs

def menu (sizes : Lengths) (ticket : Names) (i : Nat) : List Nat :=
  ((List.range (Width sizes i)).map (ticket i)).reverse

structure DistinctNames (sizes : Lengths) (carrier ticket : Names) : Prop where
  distinctCarrier : ∀ i < sizes.length, ∀ j ≤ Width sizes i, ∀ a < sizes.length, ∀ b ≤ Width sizes a,
    carrier i j = carrier a b → i = a ∧ j = b
  distinctTicket : ∀ i < sizes.length, ∀ j < Width sizes i, ∀ a < sizes.length, ∀ b < Width sizes a,
    ticket i j = ticket a b → i = a ∧ j = b
  separate : ∀ i < sizes.length, ∀ j ≤ Width sizes i, ∀ a < sizes.length, ∀ b < Width sizes a,
    carrier i j ≠ ticket a b

def PairRows (sizes : Lengths) (ticket : Names) (pairs : CNF Nat) : Prop :=
  ∀ r ∈ pairs, ∃ i < sizes.length, ∃ j < Width sizes i, ∃ a < sizes.length, ∃ b < Width sizes a,
    (i ≠ a ∨ j ≠ b) ∧ r = [(ticket i j,false),(ticket a b,false)]

theorem edge_at {sizes : Lengths} {carrier ticket : Names} {i j : Nat}
    (hi : i < sizes.length) (hj : j < Width sizes i) :
    (carrier i j,ticket i j,carrier i (j+1)) ∈ edges sizes carrier ticket :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem (List.mem_range.mpr hj)⟩

theorem edge_origin {sizes : Lengths} {carrier ticket : Names} {e : Edge}
    (he : e ∈ edges sizes carrier ticket) :
    ∃ i < sizes.length, ∃ j < Width sizes i, e = (carrier i j,ticket i j,carrier i (j+1)) := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp hi,j,List.mem_range.mp hj,rfl⟩

private theorem pairs_no_edges {sizes : Lengths} {ticket : Names} {pairs : CNF Nat}
    (hp : PairRows sizes ticket pairs) : pairs.filterMap readEdge = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := hp r hr
  rfl

private theorem pairs_no_units {sizes : Lengths} {ticket : Names} {pairs : CNF Nat}
    (hp : PairRows sizes ticket pairs) (b : Bool) : pairs.filterMap (readUnit b) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := hp r hr
  rfl

theorem form_network {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (hp : PairRows sizes ticket pairs) : network (formula sizes carrier ticket pairs) =
      (edges sizes carrier ticket,(List.range sizes.length).map fun i => carrier i (Width sizes i)) := by
  apply Prod.ext
  · simp [network,formula,rooted,stopped,List.filterMap_append,List.filterMap_map,Function.comp_def,
      readEdge,pairs_no_edges hp,sourceClause]
  · simp [network,formula,rooted,stopped,List.filterMap_append,List.filterMap_map,Function.comp_def,
      readUnit,pairs_no_units hp,sourceClause]

theorem form_roots {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (hp : PairRows sizes ticket pairs) :
    roots (formula sizes carrier ticket pairs) = (List.range sizes.length).map fun i => carrier i 0 := by
  simp [roots,formula,rooted,stopped,List.filterMap_append,List.filterMap_map,Function.comp_def,
    readUnit,pairs_no_units hp,sourceClause]

theorem form_functional {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs) :
    Functional (network (formula sizes carrier ticket pairs)).1 := by
  rw [form_network hp]
  intro a ha b hb eq
  obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin ha
  obtain ⟨u,hu,v,hv,rfl⟩ := edge_origin hb
  obtain ⟨rfl,rfl⟩ := ok.distinctCarrier i hi j hj.le u hu v hv.le eq
  rfl

theorem next_exact {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    {i j : Nat} (hi : i < sizes.length) (hj : j < Width sizes i) :
    next (network (formula sizes carrier ticket pairs)) (carrier i j) =
      some (carrier i j,ticket i j,carrier i (j+1)) := by
  rw [form_network hp]
  unfold next
  cases got : (edges sizes carrier ticket).find? (fun e => e.1 == carrier i j) with
  | none => exact ((List.find?_eq_none.mp got) _ (edge_at hi hj) (by simp)).elim
  | some e =>
    have key : (e.1 == carrier i j) = true := List.find?_some (p := fun (a : Edge) => a.1 == carrier i j) got
    obtain ⟨a,ha,b,hb,rfl⟩ := edge_origin (List.mem_of_find?_eq_some got)
    obtain ⟨rfl,rfl⟩ := ok.distinctCarrier a ha b hb.le i hi j hj.le (beq_iff_eq.mp key)
    rfl

private theorem fuel_at (sizes : Lengths) (carrier ticket : Names) {i : Nat} (hi : i < sizes.length) :
    Width sizes i ≤ (edges sizes carrier ticket).length := by
  have one : ((List.range (Width sizes i)).map fun j =>
      (carrier i j,ticket i j,carrier i (j+1))) ∈
    (List.range sizes.length).map (fun u => (List.range (Width sizes u)).map fun j =>
      (carrier u j,ticket u j,carrier u (j+1))) := List.mem_map_of_mem (List.mem_range.mpr hi)
  have bound {A : Type} (ls : List (List A)) {l : List A} (used : l ∈ ls) : l.length ≤ ls.flatten.length := by
    induction ls with
    | nil => contradiction
    | cons r rest ih =>
      rcases List.mem_cons.mp used with rfl | use
      · simp only [List.flatten_cons,List.length_append]; omega
      · have smaller := ih use
        simp only [List.flatten_cons,List.length_append]
        omega
  have got := bound _ one
  simpa [edges,List.flatMap_def] using got

theorem form_demandOf {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    {i : Nat} (hi : i < sizes.length) :
    demandOf (network (formula sizes carrier ticket pairs)) (carrier i 0) = some (menu sizes ticket i) := by
  let ns := network (formula sizes carrier ticket pairs)
  let walk := walkStep ns
  let partialMenu := fun j => ((List.range j).map (ticket i)).reverse
  let limit := Width sizes i
  let endState : Walk := (carrier i limit,partialMenu limit)
  have before (j : Nat) (hj : j ≤ limit) : walk^[j] (carrier i 0,[]) = (carrier i j,partialMenu j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have off : ns.2.contains (carrier i j) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro used
        have hit := List.contains_iff_mem.mp used
        change carrier i j ∈ (network (formula sizes carrier ticket pairs)).2 at hit
        rw [form_network hp] at hit
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
        have equal := (ok.distinctCarrier a (List.mem_range.mp ha) (Width sizes a) le_rfl i hi j (by omega) eq)
        obtain ⟨rfl,equal⟩ := equal
        omega
      have arrow : next ns (carrier i j) = some (carrier i j,ticket i j,carrier i (j+1)) :=
        next_exact ok hp hi (show j < Width sizes i from hj)
      simp only [walk,walkStep,off,Bool.false_eq_true,ite_false,arrow,Option.map_some,Option.getD_some]
      simp [partialMenu,List.range_succ]
  have stop : ns.2.contains (carrier i limit) = true := by
    apply List.contains_iff_mem.mpr
    change carrier i limit ∈ (network (formula sizes carrier ticket pairs)).2
    rw [form_network hp]
    exact List.mem_map_of_mem (List.mem_range.mpr hi)
  have after (j : Nat) : walk^[j] endState = endState := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [walk,walkStep,endState,stop,ite_true]
  have enough : limit ≤ ns.1.length := by
    change limit ≤ (network (formula sizes carrier ticket pairs)).1.length
    rw [form_network hp]
    exact fuel_at sizes carrier ticket hi
  have final : ChainMatching.walk ns (carrier i 0) = endState := by
    change walk^[ns.1.length] (carrier i 0,[]) = endState
    rw [← Nat.sub_add_cancel enough,Function.iterate_add_apply,before limit le_rfl]
    exact after _
  change (if ns.2.contains (ChainMatching.walk ns (carrier i 0)).1 then
    some (ChainMatching.walk ns (carrier i 0)).2 else none) = _
  rw [final]
  simp only [endState,stop,ite_true]
  rfl

theorem form_demands {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs) :
    demands (formula sizes carrier ticket pairs) = (List.range sizes.length).map (menu sizes ticket) := by
  unfold demands
  rw [form_roots hp,List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro i hi
  exact form_demandOf ok hp (List.mem_range.mp hi)

theorem form_view {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (rel : Arranged f (formula sizes carrier ticket pairs)) :
    SameView (layout f) (formula sizes carrier ticket pairs) := by
  have flagsAt {i j : Nat} (hi : i < sizes.length) (hj : j ≤ Width sizes i) :
      carrier i j ∈ flags (formula sizes carrier ticket pairs) := by
    by_cases last : j = Width sizes i
    · subst j
      apply flags_exact.mpr
      exact .inl ⟨false,List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))))⟩
    · apply flags_exact.mpr
      have e := edge_at (carrier := carrier) (ticket := ticket) hi
        (show j < Width sizes i from Nat.lt_of_le_of_ne hj last)
      exact .inr ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem e)),
        rfl,List.mem_cons_self ..⟩
  have ticketsOff {i j : Nat} (hi : i < sizes.length) (hj : j < Width sizes i) :
      ticket i j ∉ flags (formula sizes carrier ticket pairs) := by
    intro seen
    rcases flags_exact.mp seen with ⟨b,unit⟩ | ⟨r,hr,width,neg⟩
    · rcases List.mem_append.mp unit with prior | pair
      · rcases List.mem_append.mp prior with first | step
        · rcases List.mem_append.mp first with start | stop
          · obtain ⟨a,ha,eq⟩ := List.mem_map.mp start
            have id := congrArg (fun r : Clause Nat => (r.headD (0,false)).1) eq
            exact ok.separate a (List.mem_range.mp ha) 0 (Nat.zero_le _) i hi j hj id
          · obtain ⟨a,ha,eq⟩ := List.mem_map.mp stop
            have id := congrArg (fun r : Clause Nat => (r.headD (0,false)).1) eq
            exact ok.separate a (List.mem_range.mp ha) _ le_rfl i hi j hj id
        · obtain ⟨e,_,eq⟩ := List.mem_map.mp step
          have len := congrArg List.length eq
          simp [sourceClause] at len
      · obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := hp _ pair
        simp at eq
    · rcases List.mem_append.mp hr with prior | pair
      · rcases List.mem_append.mp prior with first | step
        · rcases List.mem_append.mp first with start | stop
          · obtain ⟨_,_,rfl⟩ := List.mem_map.mp start
            simp at width
          · obtain ⟨_,_,rfl⟩ := List.mem_map.mp stop
            simp at width
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp step
          obtain ⟨a,ha,b,hb,rfl⟩ := edge_origin he
          simp [sourceClause] at neg
          exact ok.separate a ha b hb.le i hi j hj neg.symm
      · obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := hp _ pair
        simp at width
  apply view_of_arrangement rel
  · intro r hr width
    rcases List.mem_append.mp hr with prior | pair
    · rcases List.mem_append.mp prior with first | step
      · rcases List.mem_append.mp first with start | stop
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp start
          simp at width
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp stop
          simp at width
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp step
        exact ⟨e,rfl⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := hp _ pair
      simp at width
  · intro e he
    have here := ChainMatching.edge_mem.mpr he
    rw [form_network hp] at here
    obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin here
    exact ⟨flagsAt hi (Nat.succ_le_of_lt hj),ticketsOff hi hj⟩

#print axioms form_demands
#print axioms form_view

end CanonicalResidual.ChainMatching.Resource
