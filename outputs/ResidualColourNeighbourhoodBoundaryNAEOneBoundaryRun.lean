import ResidualColourNeighbourhoodBoundaryNAEOneBoundary

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_outside)
open CanonicalResidual.BinaryTorsoPath.Articulation (Query regions region_excludes active_iff)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open SameScopeTrim (value)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)
open PhaseJoin.Cofactor

set_option maxRecDepth 19800
set_option maxHeartbeats 5500000

def fits (s : Names) : Bool := decide (s.length ≤ 8)

def selected (q : Query) : List Names := (regions q).filter fits

def armAccepts (p : Formula × Names) : Bool :=
  (assignments 8 p.2).any (fun w => (localRows p.1 p.2).evalNAE (value p.2 w))

theorem arm_accepts_exact {q : Query} {s : Names} (listed : s ∈ regions q) (small : fits s = true) :
    armAccepts (q.1,s) = true ↔ (localRows q.1 s).NAESatisfiable := by
  constructor
  · intro yes
    obtain ⟨w,_,works⟩ := List.any_eq_true.mp yes
    exact ⟨value s w,works⟩
  · intro yes
    obtain ⟨a,model,rootFalse⟩ := either_root_value yes q.2 false
    apply List.any_eq_true.mpr
    refine ⟨s.map a,?_,?_⟩
    · rw [assignments_of_fits (of_decide_eq_true small),mem_bitWords,List.length_map]
    · have agrees (x : Nat) (used : x ∈ (localRows q.1 s).vars) : value s (s.map a) x = a x := by
        rcases arm_names listed used with root | inside
        · subst x
          rw [value,List.idxOf_eq_length (region_excludes listed),rootFalse]
          simp
        · simp [value,List.idxOf_lt_length_iff.mpr inside]
      exact (CNF.evalNAE_congr agrees).trans model

theorem arm_word_count {s : Names} (small : fits s = true) :
    (assignments 8 s).length = 2^s.length :=
  ClosedComponentSqueeze.assignments_count (of_decide_eq_true small)

def inspect (q : Query) : Option Formula :=
  let chosen := selected q
  if chosen.isEmpty then none
  else if chosen.all (fun s => armAccepts (q.1,s)) then some (outsideRows q.1 chosen.flatten)
  else some [[]]

theorem selected_regions (q : Query) : selected q ⊆ regions q := fun _ used => (List.mem_filter.mp used).1

theorem inspect_progress (q : Query) : inspect q ≠ none ↔ selected q ≠ [] := by
  by_cases h : selected q = []
  · simp [inspect,h]
  · by_cases all : (selected q).all (fun s => armAccepts (q.1,s)) = true <;> simp [inspect,h,all]

theorem inspect_sat {q : Query} {g : Formula} (done : inspect q = some g) :
    g.NAESatisfiable ↔ q.1.NAESatisfiable := by
  have someBranch : selected q ≠ [] := (inspect_progress q).mp (by simp [done])
  by_cases all : (selected q).all (fun s => armAccepts (q.1,s)) = true
  · have eq : outsideRows q.1 (selected q).flatten = g := by simpa [inspect,someBranch,all] using done
    rw [← eq]
    exact remove_sat_arms q _ (selected_regions q) (fun s used =>
      (arm_accepts_exact (selected_regions q used) (List.mem_filter.mp used).2).mp (List.all_eq_true.mp all s used))
  · have eq : ([[]] : Formula) = g := by simpa [inspect,someBranch,all] using done
    rw [← eq]
    have no : ¬ q.1.NAESatisfiable := by
      intro model
      apply all
      apply List.all_eq_true.mpr
      intro s used
      exact (arm_accepts_exact (selected_regions q used) (List.mem_filter.mp used).2).mpr (arm_sat_of_source model)
    exact iff_of_false (by simp [CNF.NAESatisfiable,CNF.evalNAE,CNF.eval_cons,Clause.eval_nil]) no

private theorem selected_touches {q : Query} (has : selected q ≠ []) :
    ∃ r ∈ q.1, ¬ r ∈ outsideRows q.1 (selected q).flatten := by
  obtain ⟨s,chosen⟩ := List.exists_mem_of_ne_nil _ has
  have listed := discover_mem.mp (selected_regions q chosen)
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases listed
  have live := CNF.mem_distinctVars.mp ((active_iff q v).mp active).1
  obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp live
  refine ⟨r,used,fun kept => (mem_outside.mp kept).2 (v,b) lit ?_⟩
  exact List.mem_flatten.mpr ⟨_,chosen,seed_hit active⟩

theorem inspect_resources {q : Query} {g : Formula} (done : inspect q = some g) : Resources q.1 g := by
  have someBranch : selected q ≠ [] := (inspect_progress q).mp (by simp [done])
  by_cases all : (selected q).all (fun s => armAccepts (q.1,s)) = true
  · have eq : outsideRows q.1 (selected q).flatten = g := by simpa [inspect,someBranch,all] using done
    have sub : g.Sublist q.1 := eq ▸ List.filter_sublist
    have vars : g.vars.Sublist q.1.vars := sub.flatten.map Prod.fst
    exact ⟨sub.length_le,vars.length_le,vars.subset⟩
  · have eq : ([[]] : Formula) = g := by simpa [inspect,someBranch,all] using done
    obtain ⟨r,listed,_⟩ := selected_touches someBranch
    rw [← eq]
    exact ⟨List.length_pos_of_mem listed,Nat.zero_le _,fun _ used => by simp [vars_cons,vars_nil] at used⟩

theorem inspect_strict {q : Query} {g : Formula} (done : inspect q = some g) :
    ParityClosure.measure g < ParityClosure.measure q.1 := by
  have has : selected q ≠ [] := (inspect_progress q).mp (by simp [done])
  obtain ⟨r,listed,miss⟩ := selected_touches has
  have charge := inspect_resources done
  by_cases all : (selected q).all (fun s => armAccepts (q.1,s)) = true
  · have eq : outsideRows q.1 (selected q).flatten = g := by simpa [inspect,has,all] using done
    have short : g.length < q.1.length := by
      rw [← eq]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨r,listed,by
        intro keep
        exact miss (List.mem_filter.mpr ⟨listed,keep⟩)⟩
    have names := ParityClosure.names_not_growing charge
    unfold ParityClosure.measure
    omega
  · have eq : ([[]] : Formula) = g := by simpa [inspect,has,all] using done
    have names : 0 < q.1.numVars := by
      obtain ⟨s,chosen⟩ := List.exists_mem_of_ne_nil _ has
      obtain ⟨v,active,_⟩ := Blocks.block_cases (discover_mem.mp (selected_regions q chosen))
      exact Finset.card_pos.mpr ⟨v,List.mem_toFinset.mpr (CNF.mem_distinctVars.mp ((active_iff q v).mp active).1)⟩
    have rows := charge.rows
    have none : g.numVars = 0 := by rw [← eq]; simp [CNF.numVars,vars_cons,vars_nil]
    unfold ParityClosure.measure
    omega

def peel (f : Formula) : Option Formula := f.distinctVars.findSome? (fun v => inspect (f,v))

theorem peel_none (f : Formula) :
    peel f = none ↔ ∀ v ∈ f.distinctVars, selected (f,v) = [] := by
  rw [peel,List.findSome?_eq_none_iff]
  exact forall_congr' (fun v => forall_congr' (fun _ => not_iff_not.mp (inspect_progress (f,v))))

def advance (f : Formula) : Option Formula := (peel f).orElse (fun _ => ParityClosure.advance f)
def step (f : Formula) : Formula := (advance f).getD f

def run (f : Formula) : Nat → Formula
  | 0 => f
  | k+1 => match advance f with
    | none => f
    | some g => run g k

def close (f : Formula) : Formula := run f (ParityClosure.measure f)

theorem advance_cases {f g : Formula} (hit : advance f = some g) :
    (∃ v ∈ f.distinctVars, inspect (f,v) = some g) ∨ ParityClosure.advance f = some g := by
  cases first : peel f with
  | none => exact .inr (by simpa [advance,first] using hit)
  | some t =>
    have equal : t = g := by simpa [advance,first] using hit
    subst t
    exact .inl (List.exists_of_findSome?_eq_some first)

theorem advance_sat {f g : Formula} (hit : advance f = some g) : g.NAESatisfiable ↔ f.NAESatisfiable := by
  rcases advance_cases hit with ⟨_,_,near⟩ | prior
  · exact inspect_sat near
  · exact ParityClosure.advance_sat prior

theorem advance_resources {f g : Formula} (hit : advance f = some g) : Resources f g := by
  rcases advance_cases hit with ⟨_,_,near⟩ | prior
  · exact inspect_resources near
  · exact ParityClosure.advance_resources prior

theorem advance_strict {f g : Formula} (hit : advance f = some g) :
    ParityClosure.measure g < ParityClosure.measure f := by
  rcases advance_cases hit with ⟨_,_,near⟩ | prior
  · exact inspect_strict near
  · exact ParityClosure.advance_strict prior

theorem run_agrees (k : Nat) (f : Formula) : run f k = step^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    cases hit : advance f with
    | none =>
      have fixed : step f = f := by simp [step,hit]
      simp [run,hit,Function.iterate_fixed fixed]
    | some g =>
      rw [Function.iterate_succ_apply]
      simpa only [run,step,hit,Option.getD_some] using ih g

theorem run_sat (k : Nat) (f : Formula) : (run f k).NAESatisfiable ↔ f.NAESatisfiable := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    cases hit : advance f with
    | none => simp [run,hit]
    | some g => simpa [run,hit,ih] using advance_sat hit

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable := run_sat _ _

theorem run_terminal (k : Nat) (f : Formula) (enough : ParityClosure.measure f ≤ k) :
    advance (run f k) = none := by
  induction k generalizing f with
  | zero =>
    have size : f.length = 0 := by unfold ParityClosure.measure at enough; omega
    obtain rfl := List.length_eq_zero_iff.mp size
    rfl
  | succ k ih =>
    cases hit : advance f with
    | none => simp [run,hit]
    | some g => simpa only [run,hit] using ih g (Nat.le_of_lt_succ ((advance_strict hit).trans_le enough))

theorem close_terminal (f : Formula) :
    (∀ v ∈ (close f).distinctVars, selected (close f,v) = []) ∧ ParityClosure.advance (close f) = none := by
  have stop := run_terminal (ParityClosure.measure f) f le_rfl
  change (peel (close f)).orElse (fun _ => ParityClosure.advance (close f)) = none at stop
  cases hit : peel (close f) with
  | some g => simp [hit] at stop
  | none => exact ⟨(peel_none _).mp hit,by simpa [hit] using stop⟩

theorem rounds_resources (k : Nat) (f : Formula) : Resources f (step^[k] f) := by
  induction k generalizing f with
  | zero => exact ⟨le_rfl,le_rfl,fun _ h => h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases hit : advance f with
    | none => simpa [step,hit] using ih f
    | some g =>
      have first := advance_resources hit
      have next := ih g
      have chain : Resources f (step^[k] g) := ⟨next.rows.trans first.rows,next.literals.trans first.literals,
        fun _ used => first.names (next.names used)⟩
      simpa only [step,hit,Option.getD_some] using chain

theorem rounds_storage (f : Formula) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ LinearWires.FanoBoundary.storage f :=
  resources_encoded_size (rounds_resources k f)

#print axioms arm_accepts_exact
#print axioms arm_word_count
#print axioms inspect_sat
#print axioms inspect_resources
#print axioms inspect_strict
#print axioms run_agrees
#print axioms close_sat
#print axioms close_terminal
#print axioms rounds_storage

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary
