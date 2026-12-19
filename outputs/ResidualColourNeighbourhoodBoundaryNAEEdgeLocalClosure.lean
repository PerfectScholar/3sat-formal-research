import ResidualColourNeighbourhoodBoundaryNAEEdgeLocal

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1950000

abbrev State := Formula × List Nat

def tryPair (f : Formula) (x y : Nat) : Option State :=
  if decide (x < y) && hitRows f x == hitRows f y then
    (localDecode f [x,y]).map (fun g => (g,[x,y]))
  else none

def tryName (f : Formula) (x : Nat) : Option State :=
  f.distinctVars.findSome? (tryPair f x)

def locate (f : Formula) : Option State := f.distinctVars.findSome? (tryName f)

theorem locate_spec {f g : Formula} {changed : List Nat} (found : locate f = some (g,changed)) :
    Move f g changed ∧ List.Subset changed f.vars := by
  obtain ⟨x,usedX,takeX⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨y,usedY,takeY⟩ := List.exists_of_findSome?_eq_some takeX
  unfold tryPair at takeY
  split at takeY
  · obtain ⟨next,read,same⟩ := Option.map_eq_some_iff.mp takeY
    cases same
    refine ⟨local_decode_valid read,?_⟩
    intro v used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact CNF.mem_distinctVars.mp usedX
    · exact CNF.mem_distinctVars.mp usedY
  · contradiction

def tick (s : State) : State :=
  match locate s.1 with
  | none => s
  | some (g,marked) => (g,(s.2 ++ marked).dedup)

structure Transition (s t : State) : Prop where
  rows : t.1.length ≤ s.1.length
  literals : t.1.vars.length ≤ s.1.vars.length
  names : List.Subset t.1.vars s.1.vars
  retains : List.Subset s.2 t.2
  carries : ∀ x ∈ t.2, x ∈ s.2 ∨ x ∈ s.1.vars
  unique : t.2.Nodup
  exterior : ∀ a, Boundary s.1 t.2 a ↔ Boundary t.1 t.2 a
  sat : s.1.NAESatisfiable ↔ t.1.NAESatisfiable
  strict : t ≠ s → t.1.distinctVars.length < s.1.distinctVars.length

theorem tick_spec {s : State} (nodup : s.2.Nodup) : Transition s (tick s) := by
  cases found : locate s.1 with
  | none =>
    simp only [tick,found]
    refine ⟨le_rfl,le_rfl,fun _ used => used,fun _ used => used,fun _ used => Or.inl used,nodup,
      fun _ => Iff.rfl,Iff.rfl,fun moving => (moving rfl).elim⟩
  | some output =>
    obtain ⟨g,marked⟩ := output
    obtain ⟨edit,markNames⟩ := locate_spec found
    rw [tick,found]
    refine ⟨edit.rows,edit.literals,edit.names,?_,?_,List.nodup_dedup _,?_,edit.sat,fun _ => edit.drops⟩
    · exact fun x used => List.mem_dedup.mpr (List.mem_append_left marked used)
    · intro x used
      exact (List.mem_append.mp (List.mem_dedup.mp used)).imp id (fun inMark => markNames inMark)
    · exact boundary_weaken (fun _ used => List.mem_dedup.mpr (List.mem_append_right s.2 used)) edit.exterior

def rounds (f : Formula) (i : Nat) : State := tick^[i] (f,[])

def run (f : Formula) : State := rounds f f.distinctVars.length

structure RunSpec (f : Formula) (s : State) : Prop where
  rows : s.1.length ≤ f.length
  literals : s.1.vars.length ≤ f.vars.length
  names : List.Subset s.1.vars f.vars
  marks : List.Subset s.2 f.vars
  unique : s.2.Nodup
  exterior : ∀ a, Boundary f s.2 a ↔ Boundary s.1 s.2 a
  sat : f.NAESatisfiable ↔ s.1.NAESatisfiable

theorem rounds_spec (f : Formula) (i : Nat) : RunSpec f (rounds f i) := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl,fun _ used => used,fun _ used => (List.not_mem_nil used).elim,
      List.nodup_nil,fun _ => Iff.rfl,Iff.rfl⟩
  | succ i ih =>
    rw [rounds,Function.iterate_succ_apply']
    have next := tick_spec ih.unique
    refine ⟨next.rows.trans ih.rows,next.literals.trans ih.literals,
      fun _ used => ih.names (next.names used),fun x used => ?_,next.unique,?_,ih.sat.trans next.sat⟩
    · exact (next.carries x used).elim (fun past => ih.marks past) (fun now => ih.names now)
    · intro a
      exact (boundary_weaken next.retains ih.exterior a).trans (next.exterior a)

private theorem active_spends (f : Formula) (i : Nat) (active : tick (rounds f i) ≠ rounds f i) :
    (rounds f i).1.distinctVars.length + i ≤ f.distinctVars.length := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [rounds,Function.iterate_succ_apply'] at active ⊢
    change (tick (rounds f i)).1.distinctVars.length + (i+1) ≤ f.distinctVars.length
    have before : tick (rounds f i) ≠ rounds f i := fun eq => active (congrArg tick eq)
    have strict := (tick_spec (rounds_spec f i).unique).strict before
    have budget := ih before
    omega

theorem run_fixed (f : Formula) : tick (run f) = run f := by
  by_contra active
  have budget : (run f).1.distinctVars.length + f.distinctVars.length ≤ f.distinctVars.length :=
    active_spends f _ active
  have strict : (tick (run f)).1.distinctVars.length < (run f).1.distinctVars.length :=
    (tick_spec (rounds_spec f f.distinctVars.length).unique).strict active
  omega

theorem run_depleted (f : Formula) : locate (run f).1 = none := by
  cases found : locate (run f).1 with
  | none => rfl
  | some s =>
    obtain ⟨g,changed⟩ := s
    have reduced := (locate_spec found).1.drops
    have same := congrArg Prod.fst (run_fixed f)
    simp only [tick,found] at same
    rw [same] at reduced
    exact (Nat.lt_irrefl _ reduced).elim

theorem run_pair_terminal (f : Formula) (x y : Nat) (ordered : x < y) :
    localDecode (run f).1 [x,y] = none := by
  cases found : localDecode (run f).1 [x,y] with
  | none => rfl
  | some g =>
    obtain ⟨hx,hy,profile⟩ := local_pair_profile found
    have skipped : tryName (run f).1 x = none := List.findSome?_eq_none_iff.mp (run_depleted f) x hx
    have no : tryPair (run f).1 x y = none := List.findSome?_eq_none_iff.mp skipped y hy
    simp [tryPair,ordered,profile,found] at no

theorem run_boundary (f : Formula) (a : Nat → Bool) :
    Boundary f (run f).2 a ↔ Boundary (run f).1 (run f).2 a :=
  (rounds_spec f _).exterior a

#print axioms locate_spec
#print axioms tick_spec
#print axioms rounds_spec
#print axioms run_depleted
#print axioms run_pair_terminal
#print axioms run_boundary

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure

