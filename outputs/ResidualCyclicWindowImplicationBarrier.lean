import ResidualCyclicWindowDegreeGuidance
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Relabel

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_iff)
open ThreeSATThree (numberCopy numberCopy_injective)

set_option maxRecDepth 22500
set_option maxHeartbeats 16500000

abbrev CopyQuery := Formula × List Nat × List (List Nat)

def copyCore (f : Formula) : Formula := f.occurrenceClauses.relabel numberCopy

def copyCycleLists (f : Formula) : List (List Nat) :=
  f.distinctVars.map (fun v => (f.occurrenceCopies v).map numberCopy)

def copyOrder (f : Formula) : List Nat :=
  (copyCore f).vars ++ (List.range 4).map (fun j => numberCopy (0,f.length,j))

def cycleWires (cycles : List (List Nat)) : Formula := cycles.flatMap CNF.implicationCycle

def wiredFormula (q : CopyQuery) : Formula := q.1 ++ cycleWires q.2.2

def presentCopies (f : Formula) : CopyQuery := (copyCore f,copyOrder f,copyCycleLists f)

def copyCertificate (q : CopyQuery) : Bool :=
  (q.1.all (fun r => decide (r.length ≤ 3))) && valid q.1 q.2.1 &&
    (q.2.2.flatten.dedup == q.2.2.flatten) &&
    ((wiredFormula q).distinctVars.all (fun v => decide ((neighborNames (wiredFormula q) v).length ≤ 4)))

def cyclicWiredSAT : Set CopyQuery := {q | copyCertificate q = true ∧ (wiredFormula q).Satisfiable}

private theorem relabel_implication {α β : Type} (name : α → β) (xs : List α) :
    CNF.implicationCycle (xs.map name) = (CNF.implicationCycle xs).relabel name := by
  have path (first cur : α) (rest : List α) :
      CNF.implicationPath (name first) (name cur) (rest.map name) =
        (CNF.implicationPath first cur rest).relabel name := by
    induction rest generalizing cur with
    | nil => rfl
    | cons v vs ih => simp [CNF.implicationPath,CNF.relabel,Clause.relabel,ih]
  cases xs with
  | nil => rfl
  | cons x tail => exact path x x tail

theorem copyWires_relabel (f : Formula) :
    cycleWires (copyCycleLists f) =
      CNF.relabel numberCopy (f.distinctVars.flatMap (fun v => CNF.implicationCycle (f.occurrenceCopies v))) := by
  simp only [cycleWires,copyCycleLists,List.flatMap_map,CNF.relabel,List.map_flatMap]
  exact congrArg (fun h => f.distinctVars.flatMap h) (funext (fun v => relabel_implication numberCopy (f.occurrenceCopies v)))

theorem copy_formula_eq (f : Formula) :
    wiredFormula (presentCopies f) = f.toThreeOccurrence.relabel numberCopy := by
  change copyCore f ++ cycleWires (copyCycleLists f) = _
  rw [copyWires_relabel]
  simp only [copyCore,CNF.toThreeOccurrence,CNF.relabel,List.map_append]

theorem copies_exact (f : Formula) : (wiredFormula (presentCopies f)).Satisfiable ↔ f.Satisfiable := by
  rw [copy_formula_eq]
  exact (CNF.satisfiable_relabel numberCopy_injective f.toThreeOccurrence).trans (CNF.satisfiable_toThreeOccurrence f)

theorem copies_model_iff (f : Formula) (a : Nat → Bool) :
    (wiredFormula (presentCopies f)).eval a = true ↔
      ∃ source : Nat → Bool, f.eval source = true ∧
        ∀ x ∈ f.occurrenceClauses.vars, source x.1 = a (numberCopy x) := by
  rw [copy_formula_eq,CNF.eval_relabel]
  exact CNF.eval_toThreeOccurrence_iff f (a ∘ numberCopy)

theorem wired_formula_size (f : Formula) :
    (wiredFormula (presentCopies f)).length = f.length + f.vars.length := by
  simp [copy_formula_eq,CNF.relabel,CNF.length_toThreeOccurrence]

private theorem clause_index_live {f : Formula} {x : Nat × Nat × Nat} (used : x ∈ f.occurrenceClauses.vars) :
    x.2.1 < f.length := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,_,same⟩ := List.mem_map.mp hb
  have hc' := List.snd_lt_of_mem_zipIdx hc
  have equality := congrArg (fun l : Literal (Nat × Nat × Nat) => l.1.2.1) same
  change c.2 = x.2.1 at equality
  simpa only [Nat.add_zero,equality] using hc'

private theorem core_width {f : Formula} (wide : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ copyCore f, r.length ≤ 3 := by
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  have counts : s.length ∈ f.map List.length := by
    rw [← CNF.map_length_occurrenceClauses]
    exact List.mem_map_of_mem hs
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp counts
  simpa [Clause.relabel,← eq] using wide t ht

theorem wire_clause_size (groups : List (List Nat)) :
    ∀ r ∈ cycleWires groups, r.length = 2 := by
  intro r seen
  obtain ⟨vs,_,used⟩ := List.mem_flatMap.mp seen
  exact CNF.length_of_mem_implicationCycle _ used

theorem wired_width {q : CopyQuery} (wide : ∀ r ∈ q.1, r.length ≤ 3) :
    ∀ r ∈ wiredFormula q, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with seen | inWire
  · exact wide r seen
  · rw [wire_clause_size q.2.2 r inWire]
    decide

theorem copy_core_unique (f : Formula) : (copyCore f).vars.Nodup := by
  rw [copyCore,CNF.vars_relabel]
  exact (CNF.nodup_vars_occurrenceClauses f).map numberCopy_injective

private theorem copy_order_unique (f : Formula) : (copyOrder f).Nodup := by
  have pad : ((List.range 4).map (fun j => numberCopy (0,f.length,j))).Nodup :=
    List.nodup_range.map (fun _ _ h => congrArg (fun x : Nat × Nat × Nat => x.2.2) (numberCopy_injective h))
  refine List.nodup_append.mpr ⟨copy_core_unique f,pad,?_⟩
  intro u inside v extra same
  subst v
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp extra
  rw [copyCore,CNF.vars_relabel] at inside
  obtain ⟨x,hx,equal⟩ := List.mem_map.mp inside
  have eq := numberCopy_injective equal
  exact (Nat.lt_irrefl f.length) (by simpa only [eq] using clause_index_live hx)

theorem serial_order_valid {g : Formula} {pad : List Nat} (padSize : 4 ≤ pad.length)
    (unique : (g.vars ++ pad).Nodup) (wide : ∀ r ∈ g, r.length ≤ 3) :
    valid g (g.vars ++ pad) = true := by
  let order := g.vars ++ pad
  have enough : 4 ≤ order.length := by simp only [order,List.length_append]; omega
  have covered : covers g order = true := by
    apply List.all_eq_true.mpr
    intro r used
    have small := wide r used
    obtain ⟨pre,post,eq,_⟩ := List.eq_append_cons_of_mem used
    have serial : order = (CNF.vars pre) ++ ((r.map Prod.fst) ++ ((CNF.vars post) ++ pad)) := by
      dsimp only [order]
      rw [eq,CNF.vars_append]
      simp [CNF.vars,List.map_flatten,List.append_assoc]
    have bigger : (CNF.vars pre).length < order.length := by
      rw [serial]
      simp only [List.length_append]
      omega
    apply List.any_eq_true.mpr
    refine ⟨bagAt order (CNF.vars pre).length,List.mem_map_of_mem (List.mem_range.mpr bigger),?_⟩
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨i,hi,position⟩ := List.mem_iff_getElem.mp hl
    have slot : (CNF.vars pre).length+i < order.length := by
      rw [serial]
      simp only [List.length_append,List.length_map]
      omega
    have here : nameAt order ((CNF.vars pre).length+i) = l.1 := by
      rw [nameAt,Nat.mod_eq_of_lt slot,List.getD_eq_getElem _ _ slot]
      have boundary : i < ((r.map Prod.fst) ++ ((CNF.vars post) ++ pad)).length := by
        simp only [List.length_append,List.length_map]
        omega
      have onMap : i < (r.map Prod.fst).length := by simpa only [List.length_map] using hi
      simp only [serial]
      calc
        _ = ((r.map Prod.fst) ++ (CNF.vars post ++ pad))[i] := by
          simpa only [Nat.add_comm] using (List.getElem_append_right' (CNF.vars pre) boundary).symm
        _ = l.1 := by rw [List.getElem_append_left onMap,List.getElem_map,position]
    have smallSlot : i ≤ 2 := by omega
    apply List.contains_iff_mem.mpr
    rw [← here]
    interval_cases i <;> simp [names,bagAt]
  change valid g order = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true enough,beq_iff_eq.mpr (List.dedup_eq_self.mpr unique)⟩,covered⟩

theorem copy_core_valid {f : Formula} (wide : ∀ r ∈ f, r.length ≤ 3) :
    valid (copyCore f) (copyOrder f) = true :=
  serial_order_valid (by simp) (copy_order_unique _) (core_width wide)

theorem copy_cycles_disjoint (f : Formula) : (copyCycleLists f).flatten.Nodup := by
  simp only [copyCycleLists,List.flatten_eq_flatMap,List.flatMap_map,List.nodup_flatMap]
  constructor
  · intro v _
    unfold CNF.occurrenceCopies
    exact ((CNF.nodup_vars_occurrenceClauses f).filter _).map numberCopy_injective
  · apply (CNF.nodup_distinctVars f).imp
    intro v w different
    change List.Disjoint ((f.occurrenceCopies v).map numberCopy) ((f.occurrenceCopies w).map numberCopy)
    rw [List.disjoint_left]
    intro u hv hw
    obtain ⟨x,hx,numberX⟩ := List.mem_map.mp hv
    obtain ⟨y,hy,numberY⟩ := List.mem_map.mp hw
    have same := numberCopy_injective (numberX.trans numberY.symm)
    subst y
    have tagV := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have tagW := beq_iff_eq.mp (List.mem_filter.mp hy).2
    exact different (tagV.symm.trans tagW)

private def otherInRow (u : Nat) (r : Clause Nat) : List Nat :=
  if (r.map Prod.fst).contains u then (r.map Prod.fst).filter (fun v => v != u) else []

private def neighborPool (f : Formula) (u : Nat) : List Nat := f.flatMap (otherInRow u)

private theorem row_pool_length {r : Clause Nat} {k : Nat} (width : r.length ≤ k) (u : Nat) :
    (otherInRow u r).length ≤ (k-1) * (r.map Prod.fst).count u := by
  by_cases here : u ∈ r.map Prod.fst
  · have positive : 1 ≤ (r.map Prod.fst).count u := List.count_pos_iff.mpr here
    have cut := List.length_eq_length_filter_add (l := r.map Prod.fst) (fun v => v == u)
    have count : ((r.map Prod.fst).filter (fun v => v == u)).length = (r.map Prod.fst).count u := by
      rw [List.count_eq_countP,List.countP_eq_length_filter]
    simp only [otherInRow,List.contains_iff_mem.mpr here,ite_true]
    have small : ((r.map Prod.fst).filter (fun v => v != u)).length ≤ k-1 := by
      rw [count,List.length_map] at cut
      change r.length = (r.map Prod.fst).count u + ((r.map Prod.fst).filter (fun v => v != u)).length at cut
      omega
    exact small.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k-1) positive)
  · simp [otherInRow,here]

private theorem pool_length {f : Formula} {k : Nat} (wide : ∀ r ∈ f, r.length ≤ k) (u : Nat) :
    (neighborPool f u).length ≤ (k-1)*f.vars.count u := by
  induction f with
  | nil => simp [neighborPool]
  | cons r rest ih =>
    have rowBound := row_pool_length (wide r List.mem_cons_self) u
    have tailBound := ih (fun s hs => wide s (List.mem_cons_of_mem _ hs))
    have combined := Nat.add_le_add rowBound tailBound
    rw [show CNF.vars (r :: rest) = r.map Prod.fst ++ CNF.vars rest by simp [CNF.vars]]
    change ((otherInRow u r) ++ neighborPool rest u).length ≤ (k-1)*(List.map Prod.fst r ++ CNF.vars rest).count u
    simpa only [List.count_append,Nat.mul_add,List.length_append] using combined

private theorem edge_in_pool {f : Formula} {u v : Nat} (edge : adjacent f u v = true) :
    v ∈ neighborPool f u := by
  obtain ⟨diff,r,hr,⟨b,ub⟩,⟨c,vc⟩⟩ := adjacent_iff.mp edge
  have left : u ∈ r.map Prod.fst := List.mem_map.mpr ⟨(u,b),ub,rfl⟩
  have right : v ∈ r.map Prod.fst := List.mem_map.mpr ⟨(v,c),vc,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,?_⟩
  simp only [otherInRow,List.contains_iff_mem.mpr left,ite_true,List.mem_filter]
  exact ⟨right,bne_iff_ne.mpr diff.symm⟩

private theorem core_count (f : Formula) (v : Nat) : (copyCore f).vars.count v ≤ 1 :=
  (List.nodup_iff_count_le_one.mp (copy_core_unique f)) v

private theorem wire_count (f : Formula) (v : Nat) : (cycleWires (copyCycleLists f)).vars.count v ≤ 2 := by
  rw [copyWires_relabel]
  apply CNF.count_vars_relabel_le_of_injOn _ _ numberCopy_injective.injOn
  intro x
  have total := CNF.count_vars_toThreeOccurrence f x
  simp only [CNF.toThreeOccurrence,CNF.vars_append,List.count_append] at total
  have lo := (List.nodup_iff_count_le_one.mp (CNF.nodup_vars_occurrenceClauses f)) x
  omega

theorem copied_degree_bound {f : Formula} (wide : ∀ r ∈ f, r.length ≤ 3) (u : Nat) :
    (neighborNames (wiredFormula (presentCopies f)) u).length ≤ 4 := by
  let core := copyCore f
  let wires := cycleWires (copyCycleLists f)
  change (neighborNames (core ++ wires) u).length ≤ 4
  have nd : (neighborNames (core ++ wires) u).Nodup := (CNF.nodup_distinctVars _).filter _
  have subset : neighborNames (core ++ wires) u ⊆ neighborPool core u ++ neighborPool wires u := by
    intro v used
    have within := edge_in_pool (List.mem_filter.mp used).2
    simpa only [neighborPool,List.flatMap_append] using within
  have total := nd.length_le_of_subset subset
  have first := pool_length (core_width wide) u
  have last := pool_length (f := wires) (k := 2) (fun r used => (wire_clause_size (copyCycleLists f) r used).le) u
  have one := core_count f u
  have two := wire_count f u
  change (neighborPool core u).length ≤ (3-1)*core.vars.count u at first
  change (neighborPool wires u).length ≤ (2-1)*wires.vars.count u at last
  change core.vars.count u ≤ 1 at one
  change wires.vars.count u ≤ 2 at two
  simp only [List.length_append] at total
  omega

theorem copies_certificate {f : Formula} (wide : ∀ r ∈ f, r.length ≤ 3) :
    copyCertificate (presentCopies f) = true := by
  unfold copyCertificate
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨List.all_eq_true.mpr (fun r h => decide_eq_true (core_width wide r h)),
    copy_core_valid wide⟩,beq_iff_eq.mpr (List.dedup_eq_self.mpr (copy_cycles_disjoint f))⟩,
    List.all_eq_true.mpr (fun u _ => decide_eq_true (copied_degree_bound wide u))⟩

#print axioms copy_formula_eq
#print axioms copies_exact
#print axioms copies_model_iff
#print axioms wired_formula_size
#print axioms serial_order_valid
#print axioms copy_core_valid
#print axioms copy_cycles_disjoint
#print axioms copied_degree_bound
#print axioms copies_certificate

end CanonicalResidual.SettledCutBarriers.CyclicWindow
