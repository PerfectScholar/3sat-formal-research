import ResidualGuardedParityCut
import ResidualPhaseAffineViews
import ResidualBoundedPivot
import ResidualAffineWidthTwo

/-! Substitute a narrow affine pivot before resolving an unrestricted pivot. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open AffineWidthTwo (Narrow)
open Neighbourhood.AffineViews (otherNames choose choose_spec defines_bit)

abbrev Summary := Equations × CNF Nat

def Holds (s : Summary) (a : Assignment) : Prop := s.1.Holds a ∧ s.2.eval a = true

def renameLiteral (v w : Nat) (offset : Bool) (l : Literal Nat) : Literal Nat :=
  if l.1 = v then (w,offset + l.2) else l

def replace (f : CNF Nat) (v w : Nat) (offset : Bool) : CNF Nat :=
  f.map fun c => c.map (renameLiteral v w offset)

def anchored (f : CNF Nat) (v : Nat) (e : Eqn) : Option (CNF Nat) :=
  match otherNames (v,e) with
  | [] => some (f.restrict v e.rhs)
  | [w] => some (replace f v w e.rhs)
  | _ => none

def step (ns : List Nat) (s : Summary) (v : Nat) : Option Summary :=
  match choose s.1 v with
  | none => some (s.1, BoundedPivot.output (s.2,v))
  | some e => (anchored s.2 v e).map fun f => (AffineRows.step ns v s.1,f)

private theorem alias_eval (v w : Nat) (off : Bool) (a : Assignment) (l : Literal Nat) :
    Literal.eval a (renameLiteral v w off l) = Literal.eval (Function.update a v (off + a w)) l := by
  rcases l with ⟨u,b⟩
  by_cases same : u = v
  · subst u
    cases off <;> cases h : a w <;> cases b <;> simp [renameLiteral,Literal.eval,h] <;> rfl
  · simp [renameLiteral,Literal.eval,same,Function.update_of_ne]

private theorem replace_eval (f : CNF Nat) (v w : Nat) (off : Bool) (a : Assignment) :
    (replace f v w off).eval a = f.eval (Function.update a v (off+a w)) := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [replace,List.forall_mem_map]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  simp only [Clause.eval_eq_true_iff,List.mem_map]
  have point (l : Literal Nat) : a (renameLiteral v w off l).1 = (renameLiteral v w off l).2 ↔
      Function.update a v (off+a w) l.1 = l.2 := by
    simpa only [Literal.eval_eq_true_iff] using Bool.eq_iff_iff.mp (alias_eval v w off a l)
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,yes⟩
    exact ⟨l,hl,(point l).mp yes⟩
  · rintro ⟨l,hl,yes⟩
    exact ⟨renameLiteral v w off l,⟨l,hl,rfl⟩,(point l).mpr yes⟩

theorem anchored_exact {f : CNF Nat} {v : Nat} {e : Eqn} {out : CNF Nat}
    (hit : anchored f v e = some out) (a : Assignment) :
    out.eval a = f.eval (Neighbourhood.AffineViews.restore (v,e) a) := by
  unfold anchored at hit
  split at hit
  · rename_i empty
    obtain rfl := Option.some.inj hit
    rw [CNF.eval_restrict,Neighbourhood.AffineViews.restore,Neighbourhood.AffineViews.bit,empty]
    simp
  · rename_i w single
    obtain rfl := Option.some.inj hit
    rw [replace_eval,Neighbourhood.AffineViews.restore,Neighbourhood.AffineViews.bit,single]
    simp
  · contradiction

private theorem touching_small {e : Eqn} {v : Nat} (distinct : e.vars.Nodup)
    (uses : v ∈ e.vars) (wide : e.vars.length ≤ 2) : (e.vars.toFinset.erase v).card ≤ 1 := by
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr uses),List.toFinset_card_of_nodup distinct]
  omega

private theorem otherNames_small {e : Eqn} {v : Nat} (distinct : e.vars.Nodup)
    (uses : v ∈ e.vars) (wide : e.vars.length ≤ 2) : (otherNames (v,e)).length ≤ 1 := by
  have unique : (otherNames (v,e)).Nodup := List.filter_sublist.nodup distinct
  rw [← List.toFinset_card_of_nodup unique]
  refine (Finset.card_le_card (t := e.vars.toFinset.erase v) ?_).trans (touching_small distinct uses wide)
  intro x hx
  have raw := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact Finset.mem_erase.mpr ⟨by simpa using raw.2,List.mem_toFinset.mpr raw.1⟩

theorem anchored_total {f : CNF Nat} {v : Nat} {e : Eqn} (distinct : e.vars.Nodup)
    (uses : v ∈ e.vars) (wide : e.vars.length ≤ 2) : (anchored f v e).isSome = true := by
  have short := otherNames_small distinct uses wide
  unfold anchored
  split
  · rfl
  · rfl
  · rename_i noEmpty noSingle
    cases h : otherNames (v,e) with
    | nil => exact (noEmpty h).elim
    | cons w tail =>
      cases tail with
      | nil => exact (noSingle w h).elim
      | cons u rest => simp [h] at short

theorem step_total {ns : List Nat} {s : Summary} (distinct : ns.Nodup)
    (ok : Board ns s.1) (width : Narrow s.1) (v : Nat) : (step ns s v).isSome = true := by
  cases h : choose s.1 v with
  | none => simp [step,h]
  | some e =>
    obtain ⟨he,hv⟩ := choose_spec h
    simpa only [step,h,Option.isSome_map] using anchored_total (f := s.2) ((ok e he).nodup distinct) hv (width e he)

theorem step_exact {ns : List Nat} {s out : Summary} {v : Nat}
    (distinct : ns.Nodup) (ok : Board ns s.1) (hit : step ns s v = some out) (a : Assignment) :
    Holds out a ↔ ∃ b : Bool, Holds s (Function.update a v b) := by
  cases h : choose s.1 v with
  | none =>
    have unaffected (b : Bool) : s.1.Holds (Function.update a v b) ↔ s.1.Holds a := by
      apply forall_congr' fun e => forall_congr' fun he => ?_
      have absent : v ∉ e.vars := fun present =>
        (List.find?_eq_none.mp h e he) (List.contains_iff_mem.mpr present)
      unfold AffineEquation.Holds
      rw [List.map_congr_left (g := a) (fun x hx => Function.update_of_ne
        (fun eq : x = v => absent (eq ▸ hx)) b a)]
    obtain rfl := Option.some.inj (by simpa only [step,h] using hit)
    simp only [Holds,BoundedPivot.output_exact,unaffected]
    exact ⟨fun ⟨aff,⟨b,cnf⟩⟩ => ⟨b,aff,cnf⟩,fun ⟨b,aff,cnf⟩ => ⟨aff,b,cnf⟩⟩
  | some e =>
    obtain ⟨he,hv⟩ := choose_spec h
    have unique := (ok e he).nodup distinct
    cases emitted : anchored s.2 v e with
    | none => simp [step,h,emitted] at hit
    | some f =>
      obtain rfl := Option.some.inj (by simpa only [step,h,emitted,Option.map_some] using hit)
      change (AffineRows.step ns v s.1).Holds a ∧ f.eval a = true ↔ _
      rw [AffineRows.step_exact distinct ok,anchored_exact emitted]
      constructor
      · rintro ⟨⟨b,aff⟩,cnf⟩
        have same := (defines_bit (r := (v,e)) unique hv a b).mp (aff e he)
        exact ⟨b,aff,by simpa only [Neighbourhood.AffineViews.restore,← same] using cnf⟩
      · rintro ⟨b,aff,cnf⟩
        have same := (defines_bit (r := (v,e)) unique hv a b).mp (aff e he)
        exact ⟨⟨b,aff⟩,by simpa only [Neighbourhood.AffineViews.restore,← same] using cnf⟩

theorem anchored_clause_count {f out : CNF Nat} {v : Nat} {e : Eqn}
    (hit : anchored f v e = some out) : out.length ≤ f.length := by
  unfold anchored at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact CNF.length_restrict_le ..
  · obtain rfl := Option.some.inj hit
    simp [replace]
  · contradiction

theorem single_clause_count {ns : List Nat} {s out : Summary} {v : Nat}
    (one : s.2.length ≤ 1) (hit : step ns s v = some out) : out.2.length ≤ 1 := by
  cases h : choose s.1 v with
  | none =>
    obtain rfl := Option.some.inj (by simpa only [step,h] using hit)
    have localCount : (BoundedPivot.localRows (s.2,v)).length ≤ 1 :=
      (List.length_filter_le _ _).trans one
    have bound : (BoundedPivot.summary (s.2,v)).length ≤ (BoundedPivot.localRows (s.2,v)).length := by
      have work := BoundedPivot.summary_bound (s.2,v)
      have cases : (BoundedPivot.localRows (s.2,v)).length = 0 ∨
          (BoundedPivot.localRows (s.2,v)).length = 1 := by omega
      rcases cases with count | count <;> simpa [count] using work
    have split := List.length_eq_countP_add_countP (PairProjection.touches (v,v)) (l := s.2)
    simp only [List.countP_eq_length_filter] at split
    change s.2.length = (BoundedPivot.localRows (s.2,v)).length +
      (BoundedPivot.outsideRows (s.2,v)).length at split
    simp only [BoundedPivot.output,List.length_append]
    omega
  | some e =>
    cases r : anchored s.2 v e with
    | none => simp [step,h,r] at hit
    | some f =>
      obtain rfl := Option.some.inj (by simpa only [step,h,r,Option.map_some] using hit)
      exact (anchored_clause_count r).trans one

private theorem canonical_width {ns : List Nat} (distinct : ns.Nodup) (e : Eqn) :
    (AffineRows.canonical ns e).vars.length ≤ e.vars.length := by
  have h : (AffineRows.canonical ns e).vars.Nodup := List.filter_sublist.nodup distinct
  rw [← List.toFinset_card_of_nodup h]
  refine (Finset.card_le_card (t := e.vars.toFinset) ?_).trans (List.toFinset_card_le _)
  intro x hmem
  have coefficient := (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2
  by_contra absent
  have no : x ∉ e.vars := fun h => absent (List.mem_toFinset.mpr h)
  have zero (vs : List Nat) (no : x ∉ vs) : XORSAT.coefficient vs x = false := by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      have notV : x ≠ v := fun eq => no (eq ▸ List.mem_cons_self)
      change decide (v = x) + XORSAT.coefficient rest x = false
      have miss : decide (v = x) = false := decide_eq_false (Ne.symm notV)
      rw [miss,ih (fun h => no (List.mem_cons_of_mem _ h))]
      decide
  rw [zero _ no] at coefficient
  contradiction

theorem normalize_narrow (F : Equations) (width : Narrow F) :
    Narrow (AffineRows.normalize (XORSAT.labels F) F) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp he)).1
  exact (canonical_width (XORSAT.nodup_labels F) p).trans (width p hp)

private theorem clear_width {ns : List Nat} {v : Nat} {e p : Eqn}
    (distinct : ns.Nodup) (eb : e.vars.Sublist ns) (pb : p.vars.Sublist ns)
    (ew : e.vars.length ≤ 2) (pw : p.vars.length ≤ 2) (pick : v ∈ p.vars) :
    (AffineRows.clear ns v p e).vars.length ≤ 2 := by
  by_cases use : e.vars.contains v = true
  · rw [AffineRows.clear,ite_eq_left use]
    have eN := eb.nodup distinct
    have pN := pb.nodup distinct
    have shortE := touching_small eN (List.contains_iff_mem.mp use) ew
    have shortP := touching_small pN pick pw
    have nodup : (AffineRows.plus ns e p).vars.Nodup := List.filter_sublist.nodup distinct
    rw [← List.toFinset_card_of_nodup nodup]
    have sub : (AffineRows.plus ns e p).vars.toFinset ⊆ e.vars.toFinset.erase v ∪ p.vars.toFinset.erase v := by
      intro x hx
      have coeff := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
      rw [AffineRows.coefficient_mem _ eN,AffineRows.coefficient_mem _ pN] at coeff
      have ne : x ≠ v := by
        rintro rfl
        rw [use,List.contains_iff_mem.mpr pick] at coeff
        contradiction
      cases one : e.vars.contains x with
      | true => exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,
          List.mem_toFinset.mpr (List.contains_iff_mem.mp one)⟩)
      | false =>
        rw [one] at coeff
        change (0 : Bool) + p.vars.contains x = true at coeff
        have two : p.vars.contains x = true := by simpa only [zero_add] using coeff
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,
          List.mem_toFinset.mpr (List.contains_iff_mem.mp two)⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add shortE shortP))
  · rwa [AffineRows.clear,ite_eq_right use]

theorem board_step_narrow {ns : List Nat} {F : Equations} (distinct : ns.Nodup)
    (ok : Board ns F) (width : Narrow F) (v : Nat) : Narrow (AffineRows.step ns v F) := by
  cases h : F.find? (fun e => e.vars.contains v) with
  | none => simpa only [AffineRows.step,h,Option.elim_none] using width
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    have hv := List.contains_iff_mem.mp (List.find?_some (p := fun e : Eqn => e.vars.contains v) h)
    intro e he
    have used : e ∈ AffineRows.trim (F.map (AffineRows.clear ns v p)) := by
      simpa only [AffineRows.step,h,Option.elim_some] using he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp used)).1
    exact clear_width distinct (ok q hq) (ok p hp) (width q hq) (width p hp) hv

theorem step_board {ns : List Nat} {s out : Summary} {v : Nat} (distinct : ns.Nodup)
    (ok : Board ns s.1) (width : Narrow s.1) (hit : step ns s v = some out) :
    Board ns out.1 ∧ Narrow out.1 ∧ out.1.length ≤ s.1.length := by
  cases h : choose s.1 v with
  | none =>
    obtain rfl := Option.some.inj (by simpa only [step,h] using hit)
    exact ⟨ok,width,le_rfl⟩
  | some e =>
    cases r : anchored s.2 v e with
    | none => simp [step,h,r] at hit
    | some f =>
      obtain rfl := Option.some.inj (by simpa only [step,h,r,Option.map_some] using hit)
      exact ⟨AffineRows.step_board v ok,board_step_narrow distinct ok width v,AffineRows.step_length ..⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.step_total
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.step_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.single_clause_count
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.normalize_narrow
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.step_board
