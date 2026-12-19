import ResidualPhaseChoicePathExact

namespace CanonicalResidual.ProjectionWidth.ChoiceLeaf

open Cslib.Logic.PL
open ChoicePath (compatible across remaining)
open BinaryAffine (Lit blocked)
open BoundaryStates (Fits)

def feasible (table : CNF Nat) (l : Lit) : Bool := !blocked table [l]

def trim (table : CNF Nat) (rows : CNF Nat) : CNF Nat := rows.map (List.filter (feasible table))

def others (r : Clause Nat) (rows : CNF Nat) : CNF Nat := rows.filter (· != r)

def neighbors (table : CNF Nat) (r : Clause Nat) (rest : CNF Nat) : CNF Nat :=
  rest.filter (fun s => !across table r s)

def eligible (table : CNF Nat) (rows : CNF Nat) (r : Clause Nat) : Bool :=
  decide ((neighbors table r (others r rows)).length ≤ 1)

def pick (table : CNF Nat) (rows : CNF Nat) : Option (Clause Nat) := rows.find? (eligible table rows)

def restrictRow (table : CNF Nat) (r s : Clause Nat) : Clause Nat :=
  if across table r s then s else s.filter (fun b => r.any (fun a => compatible table a b))

def contract (table : CNF Nat) (rows : CNF Nat) (r : Clause Nat) : CNF Nat :=
  (others r rows).map (restrictRow table r)

def advance (table : CNF Nat) (rows : CNF Nat) : CNF Nat :=
  if rows.contains [] then rows else (pick table rows).elim rows (contract table rows)

def sweep (table : CNF Nat) (rows : CNF Nat) : CNF Nat := (advance table)^[rows.length] rows

def decideResidual (rows : CNF Nat) : Option Bool :=
  if rows.contains [] then some true else if rows.isEmpty then some false else none

def run (table : CNF Nat) (rows : CNF Nat) : Option Bool :=
  if blocked table [] then some true else decideResidual (sweep table (trim table rows))

def attempt (f : CNF Nat) : Option Bool := run (BinaryAffine.setup f).2 (remaining f)

def refute (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ChoicePath.refute f)

theorem restrict_sublist (table : CNF Nat) (r s : Clause Nat) : (restrictRow table r s).Sublist s := by
  unfold restrictRow
  split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem contract_length {table : CNF Nat} {rows : CNF Nat} {r : Clause Nat} (used : r ∈ rows) :
    (contract table rows r).length < rows.length := by
  rw [contract,List.length_map]
  induction rows with
  | nil => simp at used
  | cons s tail ih =>
    by_cases eq : s = r
    · subst s
      simp only [others,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le ..)
    · have present : r ∈ tail := (List.mem_cons.mp used).resolve_left (Ne.symm eq)
      have small := ih present
      simpa [others,eq] using small

theorem advance_fixed {table : CNF Nat} {rows : CNF Nat} (fixed : rows.contains [] = true ∨ pick table rows = none) :
    advance table rows = rows := by
  rcases fixed with empty | noLeaf
  · simp only [advance,empty,ite_true]
  · simp [advance,noLeaf]

theorem advance_decreases {table : CNF Nat} {rows : CNF Nat}
    (progress : ¬ (rows.contains [] = true ∨ pick table rows = none)) : (advance table rows).length < rows.length := by
  have noEmpty : rows.contains [] ≠ true := fun h => progress (Or.inl h)
  cases chosen : pick table rows with
  | none => exact (progress (Or.inr chosen)).elim
  | some r =>
    have used : r ∈ rows := List.mem_of_find?_eq_some chosen
    rw [advance,if_neg noEmpty,chosen]
    exact contract_length used

theorem sweep_terminal (table : CNF Nat) (rows : CNF Nat) :
    (sweep table rows).contains [] = true ∨ pick table (sweep table rows) = none := by
  have stable {g : CNF Nat} (h : g.contains [] = true ∨ pick table g = none) (n : Nat) :
      (advance table)^[n] g = g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,advance_fixed h]
  have limit (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) :
      ((advance table)^[n] g).contains [] = true ∨ pick table ((advance table)^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have nil : g = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      subst g
      exact Or.inr rfl
    | succ n ih =>
      by_cases fixed : g.contains [] = true ∨ pick table g = none
      · rwa [stable fixed]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have step := advance_decreases fixed; omega)
  exact limit rows.length rows le_rfl

theorem compatible_symm (table : CNF Nat) (a b : Lit) : compatible table a b = compatible table b a := by
  have swap : blocked table [a,b] = blocked table [b,a] := by
    apply Bool.eq_iff_iff.mpr
    simp only [blocked,List.any_eq_true,List.all_eq_true,List.contains_iff_mem,List.mem_cons]
    simp [or_comm]
  simp only [compatible,swap]

theorem across_symm (table : CNF Nat) (p s : Clause Nat) : across table p s = across table s p := by
  apply Bool.eq_iff_iff.mpr
  simp only [across,List.all_eq_true]
  constructor
  · intro yes b hb a ha
    simpa only [compatible_symm table b a] using yes a ha b hb
  · intro yes a ha b hb
    simpa only [compatible_symm table a b] using yes b hb a ha

/-- Three distinct neighbors of a clause obstruct every order permitted by the path scan. -/
theorem three_neighbors_block_order {table : CNF Nat} {rows : CNF Nat} {r a b c : Clause Nat}
    (hr : r ∈ rows) (ha : a ∈ rows) (hb : b ∈ rows) (hc : c ∈ rows)
    (distinct : ([r,a,b,c] : CNF Nat).Nodup)
    (edgeA : across table r a = false) (edgeB : across table r b = false) (edgeC : across table r c = false) :
    ChoicePath.ordered table rows = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨i,ri⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨j,aj⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨k,bk⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨l,cl⟩ := List.mem_iff_getElem?.mp hc
  have near {s : Clause Nat} {n : Nat} (atN : rows[n]? = some s) (edge : across table r s = false) :
      n ≤ i+1 ∧ i ≤ n+1 := by
    have rAt : (r,i) ∈ rows.zipIdx := List.mem_zipIdx_iff_getElem?.mpr ri
    have sAt : (s,n) ∈ rows.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atN
    have rule := (ChoicePath.ordered_iff ..).mp yes
    constructor
    · exact Nat.le_of_not_gt (fun far => Bool.false_ne_true (edge.symm.trans (rule r i s n rAt sAt far)))
    · rw [across_symm] at edge
      exact Nat.le_of_not_gt (fun far => Bool.false_ne_true (edge.symm.trans (rule s n r i sAt rAt far)))
  have scaleA := near aj edgeA
  have scaleB := near bk edgeB
  have scaleC := near cl edgeC
  have separate {p q : Clause Nat} {x y : Nat} (px : rows[x]? = some p) (qy : rows[y]? = some q) (ne : p ≠ q) : x ≠ y := by
    intro eq
    subst y
    exact ne (Option.some.inj (px.symm.trans qy))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have ra := separate ri aj distinct.1.1
  have rb := separate ri bk distinct.1.2.1
  have rc := separate ri cl distinct.1.2.2
  have ab := separate aj bk distinct.2.1.1
  have ac := separate aj cl distinct.2.1.2
  have bc := separate bk cl distinct.2.2.1
  omega

end CanonicalResidual.ProjectionWidth.ChoiceLeaf

#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.sweep_terminal
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.three_neighbors_block_order
