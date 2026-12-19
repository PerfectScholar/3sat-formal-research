import ResidualPhaseRelativeBorderNeutralCycleNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle

open Cslib.Logic.PL Cslib.Complexity

def jump (pool : List Gate) (g : Gate) : Gate :=
  (pool.find? fun h => left h == right g).getD g

def traceFrom (pool : List Gate) (g : Gate) (count : Nat) : List Gate :=
  (List.range count).map fun k => (jump pool)^[k] g

def trace (pool : List Gate) (g : Gate) : List Gate := traceFrom pool g pool.length

theorem jump_source (pool : List Gate) (g : Gate) : jump pool g=g ∨ jump pool g∈pool := by
  cases selected : pool.find? (fun h => left h == right g) with
  | none => exact .inl (by simp [jump,selected])
  | some h => exact .inr (by simpa [jump,selected] using List.mem_of_find?_eq_some selected)

private theorem jump_eq {pool : List Gate} {g h : Gate} (unique : (inside pool).Nodup)
    (used : h∈pool) (joins : left h=right g) : jump pool g=h := by
  cases picked : pool.find? (fun h => left h == right g) with
  | none =>
    have off := List.find?_eq_none.mp picked h used
    simp [joins] at off
  | some next =>
    have nextIn := List.mem_of_find?_eq_some picked
    have test := List.find?_some (p := fun h : Gate => left h == right g) picked
    have same : left next=right g := beq_iff_eq.mp test
    have sameGate := List.inj_on_of_nodup_map unique nextIn used (same.trans joins.symm)
    simp [jump,picked,sameGate]

private theorem traceFrom_succ (pool : List Gate) (g : Gate) (k : Nat) :
    traceFrom pool g (k+1)=g::traceFrom pool (jump pool g) k := by
  simp only [traceFrom,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    Function.iterate_zero_apply,Function.iterate_succ_apply]

private theorem traceFrom_matches {pool : List Gate} {root : Nat} (g : Gate) (tail : List Gate)
    (unique : (inside pool).Nodup) (sub : g::tail ⊆ pool)
    (links : (g::tail).map right=inside tail++[root]) :
    traceFrom pool g (g::tail).length=g::tail := by
  induction tail generalizing g with
  | nil => rfl
  | cons h rest ih =>
    obtain ⟨adjacent,nextLinks⟩ : right g=left h ∧ (h::rest).map right=inside rest++[root] := by
      simpa only [inside,List.map_cons,List.cons_append,List.cons.injEq] using links
    rw [List.length_cons,traceFrom_succ,jump_eq unique (sub (List.mem_cons_of_mem _ List.mem_cons_self)) adjacent.symm]
    exact congrArg (g::·) (ih h (fun _ used => sub (List.mem_cons_of_mem _ used)) nextLinks)

theorem trace_matches {pool : List Gate} {g : Gate} {tail : List Gate}
    (order : pool.Perm (g::tail)) (shape : Shape (g::tail)) : trace pool g=g::tail := by
  have unique : (inside pool).Nodup := ((order.map left).nodup_iff).mpr shape.2.1
  rw [trace,order.length_eq]
  exact traceFrom_matches g tail unique (fun _ h => order.mem_iff.mpr h) shape.2.2.1

private theorem trace_mono {pool : List Gate} {g : Gate} (used : g∈pool) : trace pool g ⊆ pool := by
  have all (k : Nat) : (jump pool)^[k] g∈pool := by
    induction k with
    | zero => exact used
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (jump_source pool ((jump pool)^[n] g)).elim (fun eq => eq.symm ▸ ih) id
  intro h present
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp present
  exact all k

def pick (f : CNF Nat) (pool : List Gate) : Option Gate :=
  pool.find? fun g => accepts f (trace pool g)

def reorderPrepare (f : CNF Nat) : CNF Nat :=
  let pool := ordered f
  (pick f pool).elim f (fun g => TwoTerminal.outsideRows f (inside (trace pool g)))

theorem reorderPrepare_sat (f : CNF Nat) : (reorderPrepare f).Satisfiable ↔ f.Satisfiable := by
  cases hit : pick f (ordered f) with
  | none => simp only [reorderPrepare,hit,Option.elim_none]
  | some g =>
    have yes := List.find?_some (p := fun g : Gate => accepts f (trace (ordered f) g)) hit
    simpa only [reorderPrepare,hit,Option.elim_some] using
      erase_sat (show tryErase f (trace (ordered f) g)=some (TwoTerminal.outsideRows f (inside (trace (ordered f) g)))
        by simp [tryErase,yes])

theorem reorderPrepare_of_permuted_ring {f out : CNF Nat} {ring : List Gate}
    (order : (ordered f).Perm ring) (hit : tryErase f ring=some out) : reorderPrepare f=out := by
  have yes := (erase_spec hit).2
  have shape : Shape ring := shapeCheck_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1
  cases ring with
  | nil => exact (shape.1 rfl).elim
  | cons g tail =>
    have candidate := trace_matches order shape
    have live : g∈ordered f := order.mem_iff.mpr List.mem_cons_self
    cases selected : pick f (ordered f) with
    | none =>
      have off := List.find?_eq_none.mp selected g live
      rw [candidate,yes] at off
      contradiction
    | some start =>
      have used := List.mem_of_find?_eq_some selected
      have safe := List.find?_some (p := fun g : Gate => accepts f (trace (ordered f) g)) selected
      have valid : Shape (trace (ordered f) start) :=
        shapeCheck_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1
      have source := trace_mono used
      have nodup := List.Nodup.of_map left valid.2.1
      have unique := List.Nodup.of_map left shape.2.1
      have count : (trace (ordered f) start).length=(g::tail).length := by
        simp [trace,traceFrom,order.length_eq]
      have more : (trace (ordered f) start).toFinset=(g::tail).toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          exact List.mem_toFinset.mpr (order.mem_iff.mp (source (List.mem_toFinset.mp hv)))
        · rw [List.toFinset_card_of_nodup nodup,List.toFinset_card_of_nodup unique,count]
      have equivalent : (trace (ordered f) start).Perm (g::tail) := by
        apply (List.perm_ext_iff_of_nodup nodup unique).mpr
        intro v
        rw [← List.mem_toFinset,more,List.mem_toFinset]
      simp only [reorderPrepare,selected,Option.elim_some,(erase_spec hit).1]
      apply List.filter_congr
      intro r _
      have same : TwoTerminal.touches (inside (trace (ordered f) start)) r =
          TwoTerminal.touches (inside (g::tail)) r := by
        rw [Bool.eq_iff_iff,TwoTerminal.touches_iff,TwoTerminal.touches_iff]
        exact exists_congr fun l => and_congr_right fun _ => (equivalent.map left).mem_iff
      rw [same]

def reorderSolve (f : CNF Nat) : Option Bool := NeutralPivot.solve (reorderPrepare f)

theorem reorderSolve_exact {f : CNF Nat} {b : Bool} (hit : reorderSolve f=some b) :
    b=true ↔ f.Satisfiable := (NeutralPivot.solve_exact hit).trans (reorderPrepare_sat f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle
