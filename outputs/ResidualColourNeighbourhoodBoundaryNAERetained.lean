import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrence
import ResidualPhaseEnvelopes

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 17000
set_option maxHeartbeats 1700000

def interior (hidden : List Nat) (r : Row) : Row :=
  r.filter (fun l => hidden.contains l.1)

def exterior (hidden : List Nat) (r : Row) : Row :=
  r.filter (fun l => !hidden.contains l.1)

def merge (hidden : List Nat) (outer inner : Nat → Bool) (x : Nat) : Bool :=
  if hidden.contains x then inner x else outer x

/-- The source row is retained once. Conditioning emits only the sides of
the NAE row which still impose a restriction on an interior assignment. -/
def emitRow (hidden : List Nat) (outer : Nat → Bool) (r : Row) : Formula :=
  let inside := interior hidden r
  let outside := exterior hidden r
  (if outside.eval outer then [] else [inside]) ++
    (if outside.eval (fun x => !(outer x)) then [] else [inside.map opposite])

def emit (f : Formula) (hidden : List Nat) (outer : Nat → Bool) : Formula :=
  f.flatMap (emitRow hidden outer)

def Boundary (f : Formula) (hidden : List Nat) (outer : Nat → Bool) : Prop :=
  ∃ a : Nat → Bool, f.evalNAE a = true ∧ ∀ x ∉ hidden, a x = outer x

private theorem split_eval (h : List Nat) (a b : Nat → Bool) (r : Row) :
    r.eval (merge h a b) = ((interior h r).eval b || (exterior h r).eval a) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    by_cases used : l.1 ∈ h
    · have yes : h.contains l.1 = true := List.contains_iff_mem.mpr used
      have inside : interior h (l::r) = l :: interior h r := by
        simp only [interior,List.filter_cons,yes,ite_true]
      have outside : exterior h (l::r) = exterior h r := by
        simp only [exterior,List.filter_cons,yes,Bool.not_true,Bool.false_eq_true,ite_false]
      rw [inside,outside,Clause.eval_cons,Clause.eval_cons,ih]
      simp [Literal.eval,merge,used,Bool.or_assoc]
    · have no : h.contains l.1 = false :=
        Bool.eq_false_iff.mpr (fun hit => used (List.contains_iff_mem.mp hit))
      have inside : interior h (l::r) = interior h r := by
        simp only [interior,List.filter_cons,no,Bool.false_eq_true,ite_false]
      have outside : exterior h (l::r) = l :: exterior h r := by
        simp only [exterior,List.filter_cons,no,Bool.not_false,ite_true]
      rw [inside,outside,Clause.eval_cons,Clause.eval_cons,ih]
      simp [Literal.eval,merge,used,Bool.or_left_comm]

private theorem complement_merge (h : List Nat) (a b : Nat → Bool) :
    (fun x => !(merge h a b x)) = merge h (fun x => !(a x)) (fun x => !(b x)) := by
  funext x
  by_cases inside : x ∈ h <;> simp [merge,inside]

private theorem flipped_eval (a : Nat → Bool) (r : Row) :
    Clause.eval a (r.map opposite) = r.eval (fun x => !(a x)) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨x,s⟩ := l
    cases s <;> cases bit : a x <;>
      simp [opposite,Clause.eval_cons,Literal.eval,bit,ih]

theorem emit_row_exact (h : List Nat) (a b : Nat → Bool) (r : Row) :
    (emitRow h a r).eval b = true ↔ Mix (merge h a b) r := by
  rw [Mix,complement_merge,split_eval,split_eval]
  rw [emitRow,CNF.eval_append,Bool.and_eq_true]
  cases pos : (exterior h r).eval a <;>
    cases neg : (exterior h r).eval (fun x => !(a x)) <;>
    simp [CNF.eval_cons,CNF.eval_nil,flipped_eval]

theorem emit_exact (f : Formula) (h : List Nat) (a b : Nat → Bool) :
    (emit f h a).eval b = true ↔ f.evalNAE (merge h a b) = true := by
  rw [emit,CNF.eval_flatMap_eq_true_iff,models_iff]
  exact forall₂_congr (fun r _ => emit_row_exact h a b r)

theorem emit_sat (f : Formula) (h : List Nat) (a : Nat → Bool) :
    (emit f h a).Satisfiable ↔ Boundary f h a := by
  constructor
  · rintro ⟨b,live⟩
    exact ⟨merge h a b,(emit_exact f h a b).mp live,fun x off => by
      simp [merge,off]⟩
  · rintro ⟨b,live,agree⟩
    have same : merge h a b = b := by
      funext x
      by_cases inside : x ∈ h
      · simp [merge,inside]
      · simp [merge,inside,agree x inside]
    exact ⟨b,(emit_exact f h a b).mpr (by simpa only [same] using live)⟩

def fits (f : Formula) (h : List Nat) : Bool :=
  f.all (fun r => decide ((interior h r).length ≤ 2))

theorem fits_iff (f : Formula) (h : List Nat) :
    fits f h = true ↔ ∀ r ∈ f, (interior h r).length ≤ 2 := by
  simp [fits,List.all_eq_true]

private theorem emit_row_width {h : List Nat} {a : Nat → Bool} {r q : Row}
    (used : q ∈ emitRow h a r) : q.length = (interior h r).length := by
  unfold emitRow at used
  rcases List.mem_append.mp used with left | right
  · split at left <;> simp_all
  · split at right <;> simp_all

theorem emit_width {f : Formula} {h : List Nat} (ok : fits f h = true) (a : Nat → Bool) :
    ∀ r ∈ emit f h a, r.length ≤ 2 := by
  intro r used
  obtain ⟨orig,fromF,here⟩ := List.mem_flatMap.mp used
  exact (emit_row_width here).trans_le ((fits_iff f h).mp ok orig fromF)

def widthTwo (f : Formula) : Bool := f.all (fun r => decide (r.length ≤ 2))

def query (f : Formula) (hidden pins : List Nat) : Option Bool :=
  let binary := emit f hidden pins.contains
  if widthTwo binary then some (TwoSAT.solve binary) else none

theorem query_exact {f : Formula} {hidden pins : List Nat} {b : Bool}
    (read : query f hidden pins = some b) :
    b = true ↔ Boundary f hidden pins.contains := by
  change (if widthTwo (emit f hidden pins.contains) then some (TwoSAT.solve (emit f hidden pins.contains))
    else none) = some b at read
  split at read
  next width =>
    cases Option.some.inj read
    exact (PhaseEnvelopes.twoSAT_correct
      (fun r used => of_decide_eq_true (List.all_eq_true.mp width r used))).trans (emit_sat ..)
  next _ => contradiction

theorem query_total {f : Formula} {hidden : List Nat} (safe : fits f hidden = true)
    (pins : List Nat) : (query f hidden pins).isSome = true := by
  have short : widthTwo (emit f hidden pins.contains) = true :=
    List.all_eq_true.mpr (fun r used => decide_eq_true (emit_width safe _ r used))
  simp [query,short]

/-- Absorption changes only the mask. Exterior variables selected earlier
are not expanded into a table before the next absorption. -/
theorem absorb_exact (f : Formula) (h : List Nat) (x : Nat) (a : Nat → Bool) :
    Boundary f (h ++ [x]) a ↔ ∃ b : Bool, Boundary f h (assignAt a x b) := by
  constructor
  · rintro ⟨model,good,agree⟩
    refine ⟨model x,model,good,fun y outside => ?_⟩
    by_cases atX : y = x
    · simp [assignAt,atX]
    · simp only [assignAt,atX,ite_false]
      exact agree y (by simp [List.mem_append,outside,atX])
  · rintro ⟨b,model,good,agree⟩
    refine ⟨model,good,fun y outer => ?_⟩
    have away : y ∉ h ∧ y ≠ x := by simpa [List.mem_append] using outer
    simpa [assignAt,away.2] using agree y away.1

theorem absorb_batch_exact (f : Formula) (h added : List Nat) (a : Nat → Bool) :
    Boundary f (h ++ added) a ↔ ∃ values : Nat → Bool, Boundary f h (merge added a values) := by
  constructor
  · rintro ⟨model,good,agree⟩
    refine ⟨model,model,good,fun x outside => ?_⟩
    by_cases addedX : x ∈ added
    · simp [merge,addedX]
    · simpa [merge,addedX] using agree x (by simp [List.mem_append,outside,addedX])
  · rintro ⟨values,model,good,agree⟩
    refine ⟨model,good,fun x outside => ?_⟩
    have off : x ∉ h ∧ x ∉ added := by simpa only [List.mem_append,not_or] using outside
    simpa [merge,off.2] using agree x off.1

theorem singleton_matches_pairs {f : Formula} (shape : DistinctNames f) (wide : Wide f)
    (x : Nat) (a : Nat → Bool) :
    Boundary f [x] a ↔ (projectByPairs f x).evalNAE a = true := by
  rw [project_by_pairs_exact shape wide x a]
  constructor
  · rintro ⟨model,good,same⟩
    refine ⟨model x,?_⟩
    have equal : assignAt a x (model x) = model := by
      funext y
      by_cases eq : y = x
      · simp [assignAt,eq]
      · simpa [assignAt,eq] using (same y (by simp [eq])).symm
    simpa only [equal] using good
  · rintro ⟨b,model⟩
    exact ⟨assignAt a x b,model,fun y off => by
      have away : y ≠ x := fun eq => off (List.mem_singleton.mpr eq)
      simp [assignAt,away]⟩

private def falsifyingPins (r : Row) : List Nat :=
  (r.filter (fun l => !l.2)).map Prod.fst

private theorem misses_outside {h : List Nat} {r : Row} (shape : (r.map Prod.fst).Nodup) :
    (exterior h r).eval (falsifyingPins r).contains = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,used,good⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have listed : l ∈ r := List.filter_sublist.subset used
  have value : (falsifyingPins r).contains l.1 = l.2 := by
    simpa [Literal.eval] using good
  cases dir : l.2
  · have present : l.1 ∈ falsifyingPins r :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,by simp [dir]⟩)
    rw [List.contains_iff_mem.mpr present,dir] at value
    exact Bool.false_ne_true value.symm
  · have present : l.1 ∈ falsifyingPins r := List.contains_iff_mem.mp (value.trans dir)
    obtain ⟨m,found,eq⟩ := List.mem_map.mp present
    obtain ⟨inside,negative⟩ := List.mem_filter.mp found
    have same : m = l := List.inj_on_of_nodup_map shape inside listed eq
    simp [same,dir] at negative

/-- The static mask test is exact for uniform binary width of this emitted
2-CNF representation. A failed row itself supplies exterior pins. -/
theorem fits_iff_all_queries {f : Formula} (shape : DistinctNames f) (h : List Nat) :
    fits f h = true ↔ ∀ pins : List Nat, (query f h pins).isSome = true := by
  refine ⟨fun safe pins => query_total safe pins,fun all => ?_⟩
  apply (fits_iff f h).mpr
  intro r used
  let pins := falsifyingPins r
  have miss := misses_outside (h := h) (shape r used)
  have present : interior h r ∈ emit f h pins.contains := by
    apply List.mem_flatMap.mpr
    exact ⟨r,used,by simp [emitRow,pins,miss]⟩
  have width : widthTwo (emit f h pins.contains) = true := by
    have answered := all pins
    by_contra off
    simp [query,off] at answered
  exact of_decide_eq_true (List.all_eq_true.mp width _ present)

#print axioms emit_exact
#print axioms query_exact
#print axioms query_total
#print axioms absorb_exact
#print axioms absorb_batch_exact
#print axioms singleton_matches_pairs
#print axioms fits_iff_all_queries

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

