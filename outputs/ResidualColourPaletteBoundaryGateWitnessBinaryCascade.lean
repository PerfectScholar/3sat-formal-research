import ResidualColourPaletteBoundaryGateWitnessBinaryProjection

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessCascade

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Table Scope)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin wide)
open WitnessProjection (stage matrix)

set_option maxRecDepth 6500
set_option maxHeartbeats 1650000

abbrev State := Option Scope

def compactRow (q : Table × ChoiceRow) : ChoiceRow :=
  (q.2.filter fun p => Support.allowedPair q.1 p p).dedup

def compact (s : Scope) : Scope :=
  (s.1,s.2.map fun r => compactRow (s.1,r))

def restrictEntry (q : Table × (Literal Nat × ChoiceRow)) : Literal Nat × ChoiceRow :=
  (q.2.1,q.2.2.filter fun p => Support.allowedPair q.1 q.2.1 p)

def restrictTable (q : Table × Table) : Table :=
  q.1.map fun row => restrictEntry (q.2,row)

def reduce (s : Scope) : State :=
  let t := compact s
  if (thin t.2).isEmpty then some t
  else
    let frame := stage t
    if frame.1.2.1 then none else some (restrictTable (t.1,matrix frame),wide t.2)

def tick (s : State) : State := s.bind reduce

def settle (s : Scope) : State := tick^[s.2.length+1] (some s)

def answer (s : State) : Option Bool := s.elim (some false) WitnessTriple.solve

def solve (s : Scope) : Option Bool := answer (settle s)

def HasCover (s : State) : Prop :=
  match s with
  | none => False
  | some q => Covered q.1 q.2

theorem reduce_eq (s : Scope) : reduce s =
    if (thin (compact s).2).isEmpty then some (compact s)
    else if (GuardImplicationTable.build (WitnessProjection.base (compact s))).1 then none
    else some (restrictTable ((compact s).1,matrix (stage (compact s))),wide (compact s).2) := rfl

theorem compact_row_mem {t : Table} {r : ChoiceRow} {p : Literal Nat} :
    p ∈ compactRow (t,r) ↔ p ∈ r ∧ Support.allowedPair t p p = true := by
  simp [compactRow]

theorem compact_row_sublist (q : Table × ChoiceRow) : (compactRow q).Sublist q.2 :=
  (List.dedup_sublist _).trans List.filter_sublist

theorem compact_row_idem (t : Table) (r : ChoiceRow) :
    compactRow (t,compactRow (t,r)) = compactRow (t,r) := by
  unfold compactRow at ⊢
  let kept := r.filter fun p => Support.allowedPair t p p
  change (kept.dedup.filter fun p => Support.allowedPair t p p).dedup = kept.dedup
  have filterSame : (kept.dedup.filter fun p => Support.allowedPair t p p) = kept.dedup := by
    apply List.filter_eq_self.mpr
    intro p hp
    exact (List.mem_filter.mp (List.mem_dedup.mp hp)).2
  rw [filterSame,List.dedup_idem]

theorem compact_idem (s : Scope) : compact (compact s) = compact s := by
  simp [compact,List.map_map,Function.comp_def,compact_row_idem]

theorem compact_exact (s : Scope) : Covered (compact s).1 (compact s).2 ↔ Covered s.1 s.2 := by
  constructor
  · rintro ⟨ps,source,pairs,hit⟩
    refine ⟨ps,?_,pairs,?_⟩
    · intro p hp
      obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (source hp)
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      exact List.mem_flatten.mpr ⟨u,hu,(compact_row_mem.mp used).1⟩
    · intro r hr
      obtain ⟨p,hp,used⟩ := hit (compactRow (s.1,r)) (List.mem_map_of_mem hr)
      exact ⟨p,(compact_row_mem.mp hp).1,used⟩
  · rintro ⟨ps,source,pairs,hit⟩
    have diag (p : Literal Nat) (hp : p ∈ ps) := (Witness.clique_exact _).mp pairs p hp p hp
    refine ⟨ps,?_,pairs,?_⟩
    · intro p hp
      obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (source hp)
      exact List.mem_flatten.mpr ⟨compactRow (s.1,r),List.mem_map_of_mem hr,compact_row_mem.mpr ⟨used,diag p hp⟩⟩
    · intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      obtain ⟨p,hp,used⟩ := hit u hu
      exact ⟨p,compact_row_mem.mpr ⟨hp,diag p used⟩,used⟩

theorem restrict_read (t u : Table) (p : Literal Nat) :
    GuardImplicationTable.read (restrictTable (t,u)) p =
      (GuardImplicationTable.read t p).filter (Support.allowedPair u p) := by
  induction t with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨key,options⟩ := e
    by_cases eq : key = p
    · subst key
      simp [restrictTable,restrictEntry,GuardImplicationTable.read]
    · have miss : (key == p) = false := Bool.eq_false_iff.mpr (fun yes => eq (beq_iff_eq.mp yes))
      simpa only [restrictTable,List.map_cons,GuardImplicationTable.read,List.find?_cons,
        restrictEntry,miss,Bool.false_eq_true,ite_false] using ih

theorem restrict_allowed (t u : Table) (p q : Literal Nat) :
    Support.allowedPair (restrictTable (t,u)) p q = true ↔
      Support.allowedPair t p q = true ∧ Support.allowedPair u p q = true := by
  rw [Support.allowedPair,restrict_read,List.contains_iff_mem,List.mem_filter]
  exact and_congr (List.contains_iff_mem.symm) Iff.rfl

theorem matrix_subrelation (s : Scope) (p q : Literal Nat)
    (allowed : Support.allowedPair (matrix (stage s)) p q = true) :
    Support.allowedPair s.1 p q = true :=
  (Bool.and_eq_true_iff.mp (WitnessProjection.matrix_exact.mp allowed).2.2.1).1

theorem restrict_preserves_matrix (s : Scope) (rs : CNF Nat) :
    Covered (restrictTable (s.1,matrix (stage s))) rs ↔ Covered (matrix (stage s)) rs := by
  constructor <;> rintro ⟨ps,source,pairs,hit⟩ <;> refine ⟨ps,source,(Witness.clique_exact _).mpr ?_,hit⟩
  · intro p hp q hq
    exact ((restrict_allowed ..).mp ((Witness.clique_exact _).mp pairs p hp q hq)).2
  · intro p hp q hq
    have good := (Witness.clique_exact _).mp pairs p hp q hq
    exact (restrict_allowed ..).mpr ⟨matrix_subrelation s p q good,good⟩

theorem reduce_exact (s : Scope) : HasCover (reduce s) ↔ Covered s.1 s.2 := by
  let t := compact s
  change HasCover (if (thin t.2).isEmpty then some t else
    if (GuardImplicationTable.build (WitnessProjection.base t)).1 then none
    else some (restrictTable (t.1,matrix (stage t)),wide t.2)) ↔ _
  by_cases empty : (thin t.2).isEmpty = true
  · rw [ite_eq_left empty]
    exact compact_exact s
  · rw [ite_eq_right empty]
    by_cases bad : (GuardImplicationTable.build (WitnessProjection.base t)).1 = true
    · rw [ite_eq_left bad]
      exact ⟨False.elim,fun sat => WitnessProjection.bad_base_refutes bad ((compact_exact s).mpr sat)⟩
    · rw [ite_eq_right bad]
      exact (restrict_preserves_matrix t _).trans
        ((WitnessProjection.project_exact (Bool.eq_false_iff.mpr bad)).symm.trans (compact_exact s))

theorem tick_exact (s : State) : HasCover (tick s) ↔ HasCover s := by
  cases s with
  | none => rfl
  | some q => exact reduce_exact q

theorem iterate_exact (s : State) (n : Nat) : HasCover (tick^[n] s) ↔ HasCover s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (tick s)).trans (tick_exact s)
  
def count : State → Nat
  | none => 0
  | some s => s.2.length

private theorem wide_short {rs : CNF Nat} (notEmpty : (thin rs).isEmpty ≠ true) :
    (wide rs).length < rs.length := by
  have sub : (wide rs).Sublist rs := List.filter_sublist
  apply lt_of_le_of_ne sub.length_le
  intro same
  have all := sub.eq_of_length same
  have filled : thin rs ≠ [] := fun e => notEmpty (List.isEmpty_iff.mpr e)
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ filled
  exact (WitnessDefault.wide_mem.mp (all.symm ▸ (WitnessDefault.thin_mem.mp hr).1)).2
    (WitnessDefault.thin_mem.mp hr).2

theorem one_step_stable_or_shorter (s : State) :
    tick (tick s) = tick s ∨ count (tick s) < count s := by
  cases s with
  | none => exact Or.inl rfl
  | some s =>
    let t := compact s
    change tick (reduce s) = reduce s ∨ count (reduce s) < s.2.length
    by_cases empty : (thin t.2).isEmpty = true
    · have out : reduce s = some t := by rw [reduce_eq,ite_eq_left empty]
      have fixed : reduce t = some t := by
        rw [reduce_eq,show compact t = t from compact_idem s,ite_eq_left empty]
      exact Or.inl (by rw [out]; exact fixed)
    · by_cases bad : (GuardImplicationTable.build (WitnessProjection.base t)).1 = true
      · have out : reduce s = none := by rw [reduce_eq,ite_eq_right empty,ite_eq_left bad]
        exact Or.inl (by rw [out]; rfl)
      · have out : reduce s = some (restrictTable (t.1,matrix (stage t)),wide t.2) := by
          rw [reduce_eq,ite_eq_right empty,ite_eq_right bad]
        rw [out]
        exact Or.inr (by simpa only [count,t,compact,List.length_map] using wide_short empty)

theorem fixed_after_budget (s : State) {n : Nat} (enough : count s ≤ n) :
    tick (tick^[n+1] s) = tick^[n+1] s := by
  induction n generalizing s with
  | zero =>
    have same := (one_step_stable_or_shorter s).resolve_right (by omega)
    simpa only [Nat.zero_add,Function.iterate_one] using same
  | succ n ih =>
    rcases one_step_stable_or_shorter s with fixed | drop
    · rw [Function.iterate_succ_apply,Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih (tick s) (by omega)

theorem settle_fixed (s : Scope) : tick (settle s) = settle s :=
  fixed_after_budget (some s) le_rfl

theorem fixed_has_no_narrow {s : Scope} (fixed : tick (some s) = some s) :
    compact s = s ∧ thin s.2 = [] := by
  let t := compact s
  change (if (thin t.2).isEmpty then some t else
    if (GuardImplicationTable.build (WitnessProjection.base t)).1 then none
    else some (restrictTable (t.1,matrix (stage t)),wide t.2)) = some s at fixed
  by_cases empty : (thin t.2).isEmpty = true
  · rw [ite_eq_left empty] at fixed
    have same : t = s := Option.some.inj fixed
    exact ⟨same,same ▸ List.isEmpty_iff.mp empty⟩
  · rw [ite_eq_right empty] at fixed
    split at fixed
    · cases fixed
    · have size := congrArg (fun (s : State) => count s) fixed
      have drop : (wide t.2).length < s.2.length := by
        simpa only [t,compact,List.length_map] using wide_short empty
      exact (Nat.ne_of_lt drop size).elim

theorem settle_normal {s t : Scope} (result : settle s = some t) : compact t = t ∧ thin t.2 = [] :=
  fixed_has_no_narrow (by simpa only [result] using settle_fixed s)

theorem fixed_scope_iff (s : Scope) : tick (some s) = some s ↔ compact s = s ∧ thin s.2 = [] := by
  refine ⟨fixed_has_no_narrow,?_⟩
  rintro ⟨clean,noNarrow⟩
  change reduce s = some s
  rw [reduce_eq,clean,noNarrow]
  rfl

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  have preservation : HasCover (settle s) ↔ Covered s.1 s.2 := iterate_exact (some s) _
  cases h : settle s with
  | none =>
    have same : false = b := Option.some.inj (by simpa only [solve,h,answer,Option.elim_none] using hit)
    cases same
    have impossible : ¬ Covered s.1 s.2 := by
      simpa only [h,HasCover,false_iff] using preservation
    exact ⟨Bool.noConfusion,fun sat => (impossible sat).elim⟩
  | some t =>
    have answer : WitnessTriple.solve t = some b := by simpa only [solve,h,answer,Option.elim_some] using hit
    exact (WitnessTriple.solve_exact answer).trans (by simpa only [h,HasCover] using preservation)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessCascade
