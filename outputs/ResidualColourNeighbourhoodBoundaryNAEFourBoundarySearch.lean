import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryProfile

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources)

set_option maxRecDepth 19800
set_option maxHeartbeats 6500000

def profile (q : Query) (ns : List Names) : List Bool := phases.map (permits q ns)

def evenMask : List Bool := phases.map evenPhase
def emptyMask : List Bool := phases.map (fun _ => false)

theorem profile_certifies {q : Query} {ns : List Names} {target : Phase → Bool}
    (same : profile q ns = phases.map target) : realizesMask q ns target = true := by
  apply List.all_eq_true.mpr
  intro b allowed
  exact beq_iff_eq.mpr ((List.map_eq_map_iff.mp same) b allowed)

def funded (f : Formula) (xs : Names) : Bool :=
  let localForm := localRows f xs
  decide (3 ≤ xs.length) && decide (8 ≤ localForm.length) && decide (24 ≤ localForm.vars.length)

theorem funded_iff (f : Formula) (xs : Names) :
    funded f xs = true ↔ 3 ≤ xs.length ∧ 8 ≤ (localRows f xs).length ∧ 24 ≤ (localRows f xs).vars.length := by
  simp [funded,and_assoc]

def finish (q : Query) (xs : Names) (seen : List Bool) : Option Formula :=
  if seen = emptyMask then some [[]]
  else if seen = evenMask then some (rewrite q.1 xs (pinNames q.2 ++ xs.take 2))
  else none

def inspect (q : Query) : Option Formula :=
  let ns := selected q
  let xs := privateNames ns
  if ordered q.2 && funded q.1 xs then finish q xs (profile q ns) else none

theorem inspect_data {q : Query} {out : Formula} (found : inspect q = some out) :
    let xs := privateNames (selected q)
    ordered q.2 = true ∧ funded q.1 xs = true ∧
      ((profile q (selected q) = emptyMask ∧ out = [[]]) ∨
        (profile q (selected q) = evenMask ∧ out = rewrite q.1 xs (pinNames q.2 ++ xs.take 2))) := by
  dsimp
  by_cases allowed : (ordered q.2 && funded q.1 (privateNames (selected q))) = true
  · have run : finish q (privateNames (selected q)) (profile q (selected q)) = some out := by
      simpa only [inspect,allowed,ite_true] using found
    have admit : ordered q.2 = true ∧ funded q.1 (privateNames (selected q)) = true := by simpa using allowed
    refine ⟨admit.1,admit.2,?_⟩
    by_cases empty : profile q (selected q) = emptyMask
    · have eq : ([[]] : Formula) = out := by simpa only [finish,empty,ite_true,Option.some.injEq] using run
      exact .inl ⟨empty,eq.symm⟩
    · by_cases parity : profile q (selected q) = evenMask
      · rw [finish,ite_eq_right empty,ite_eq_left parity,Option.some.injEq] at run
        exact .inr ⟨parity,run.symm⟩
      · simp only [finish,empty,parity,ite_false,reduceCtorEq] at run
  · simp only [inspect,allowed,ite_false,reduceCtorEq] at found

private theorem select_regions (q : Query) : selected q ⊆ regions q :=
  fun _ h => (List.mem_filter.mp h).1

private theorem label_in {xs : Names} {i : Nat} (inside : i < xs.length) : label xs i ∈ xs := by
  rw [label,List.getElem?_eq_getElem inside]
  exact List.getElem_mem inside

private theorem choose_scope {q : Query} (sorted : ordered q.2 = true)
    (live : pinNames q.2 ⊆ q.1.vars) {u v w : Nat} {rest : Names}
    (shape : privateNames (selected q) = u :: v :: w :: rest) :
    ReplacementScope q.1 (u :: v :: w :: rest) (pinNames q.2 ++ [u,v]) ∧
      w ∈ q.1.vars ∧ ∀ i : Fin 6, w ≠ label (pinNames q.2 ++ [u,v]) i.val := by
  have access (x : Nat) (used : x ∈ u :: v :: w :: rest) : x ∈ q.1.vars ∧ x ∉ pinNames q.2 :=
    selected_private (select_regions q) (shape.symm ▸ used)
  have prefixNames : [u,v] ⊆ u :: v :: w :: rest := fun _ inPair => List.mem_append_left (w :: rest) inPair
  have disjoint (x : Nat) (used : x ∈ pinNames q.2) (y : Nat) (picked : y ∈ [u,v]) : x ≠ y := by
    intro eq
    exact (access y (prefixNames picked)).2 (eq ▸ used)
  have fresh : (u :: v :: w :: rest).Nodup := shape ▸ List.nodup_dedup _
  have spare : w ≠ u ∧ w ≠ v := by
    have hu := (List.nodup_cons.mp fresh).1
    have hv := (List.nodup_cons.mp (List.nodup_cons.mp fresh).2).1
    have one : u ≠ w := fun eq => hu (by simp [eq])
    have two : v ≠ w := fun eq => hv (by simp [eq])
    exact ⟨Ne.symm one,Ne.symm two⟩
  have uv : ([u,v] : Names).Nodup := by
    have h : u ≠ v := fun eq => (List.nodup_cons.mp fresh).1 (by simp [eq])
    simp [h]
  have uniq : (pinNames q.2 ++ [u,v]).Nodup :=
    List.nodup_append.mpr ⟨pins_nodup sorted,uv,disjoint⟩
  have bound (i : Fin 6) : i.val < (pinNames q.2 ++ [u,v]).length := i.isLt
  have lookup (i : Fin 6) : label (pinNames q.2 ++ [u,v]) i.val =
      (pinNames q.2 ++ [u,v])[i.val]'(bound i) := by
    rw [label,List.getElem?_eq_getElem (bound i)]
    rfl
  refine ⟨⟨?_,?_,by simp [label,pinNames],?_⟩,(access w (by simp)).1,?_⟩
  · intro i j same
    change label (pinNames q.2 ++ [u,v]) i.val = label (pinNames q.2 ++ [u,v]) j.val at same
    rw [lookup i,lookup j] at same
    exact Fin.ext (uniq.getElem_inj_iff.mp same)
  · intro i used
    have inPins : label (pinNames q.2 ++ [u,v]) i.val ∈ pinNames q.2 := by
      fin_cases i <;> simp [label,pinNames]
    exact (access _ used).2 inPins
  · intro i
    have present := List.mem_append.mp (label_in (bound i))
    rcases present with inPins | inner
    · exact live inPins
    · exact (access _ (prefixNames inner)).1
  · intro i eq
    have present := List.mem_append.mp (label_in (bound i))
    rcases present with inPins | inner
    · exact (access w (by simp)).2 (eq.symm ▸ inPins)
    · simp [← eq,spare] at inner

theorem inspect_even_data {q : Query} (sorted : ordered q.2 = true)
    (budget : funded q.1 (privateNames (selected q)) = true) (live : pinNames q.2 ⊆ q.1.vars) :
    let xs := privateNames (selected q)
    let labels := pinNames q.2 ++ xs.take 2
    ReplacementScope q.1 xs labels ∧ ∃ w ∈ q.1.vars, w ∈ xs ∧ ∀ i : Fin 6, w ≠ label labels i.val := by
  dsimp
  have size := ((funded_iff ..).mp budget).1
  generalize shape : privateNames (selected q) = xs at size ⊢
  cases xs with
  | nil => simp at size
  | cons u tail =>
    cases tail with
    | nil => simp at size
    | cons v tail =>
      cases tail with
      | nil => simp at size
      | cons w rest =>
        obtain ⟨scope,used,apart⟩ := choose_scope sorted live shape
        exact ⟨scope,w,used,by simp,apart⟩

private theorem empty_unsat : ¬ CNF.NAESatisfiable ([[]] : Formula) := by
  rintro ⟨a,h⟩
  exact Bool.noConfusion h

theorem inspect_sat {q : Query} {out : Formula} (found : inspect q = some out) (live : pinNames q.2 ⊆ q.1.vars) :
    out.NAESatisfiable ↔ q.1.NAESatisfiable := by
  obtain ⟨sorted,funds,choice⟩ := inspect_data found
  rcases choice with ⟨empty,rfl⟩ | ⟨yes,rfl⟩
  · exact ⟨fun h => (empty_unsat h).elim,fun h => (empty_mask_unsat sorted (profile_certifies empty) h).elim⟩
  · exact rewrite_sat (inspect_even_data sorted funds live).1
      (mask_even_realizes sorted (profile_certifies yes) _)

theorem inspect_resources {q : Query} {out : Formula} (found : inspect q = some out)
    (live : pinNames q.2 ⊆ q.1.vars) : Resources q.1 out := by
  obtain ⟨sorted,funds,choice⟩ := inspect_data found
  obtain ⟨_,rows,lits⟩ := (funded_iff ..).mp funds
  rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · have many := rows.trans (List.length_filter_le _ _)
    exact ⟨by simpa using (show 1 ≤ q.1.length by omega),by simp [vars_cons,vars_nil],
      by simp [vars_cons,vars_nil]⟩
  · exact rewrite_resources (inspect_even_data sorted funds live).1 rows lits

theorem inspect_strict {q : Query} {out : Formula} (found : inspect q = some out)
    (live : pinNames q.2 ⊆ q.1.vars) : ParityClosure.measure out < ParityClosure.measure q.1 := by
  obtain ⟨sorted,funds,choice⟩ := inspect_data found
  obtain ⟨_,rows,lits⟩ := (funded_iff ..).mp funds
  rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · have many := rows.trans (List.length_filter_le _ _)
    have tiny : ParityClosure.measure ([[]] : Formula) = 1 := rfl
    rw [tiny]
    unfold ParityClosure.measure
    omega
  · obtain ⟨scope,w,used,inside,apart⟩ := inspect_even_data sorted funds live
    exact rewrite_strict scope rows lits used inside apart

#print axioms profile_certifies
#print axioms inspect_even_data
#print axioms inspect_sat
#print axioms inspect_resources
#print axioms inspect_strict

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
