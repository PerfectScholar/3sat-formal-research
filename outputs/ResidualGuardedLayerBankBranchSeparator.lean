import ResidualGuardedLayerBankBranchComponentSolve

/-! Erase a separator only from the incidence scopes. Assign each whole
constraint to the header or an independent group before fixing its value. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows mem_local)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components (atSeed discover_mem seed_hit seed_catalogued catalogue_ready)
open ClosedComponentSqueeze (allNames)

set_option maxHeartbeats 1600000

abbrev Request := Query × Nat
abbrev Prepared := Query × List Query

def outside (v : Nat) (r : Clause Nat) : Clause Nat := eraseRow [v] r

def layout (q : Query) (v : Nat) : CNF Nat := (scopes q).map (outside v)

def blocks (q : Query) (v : Nat) : List Names := ClosedComponentSqueeze.components (layout q v)

def header (q : Query) (v : Nat) : Query :=
  (q.1.filter (fun r => (outside v r).isEmpty),q.2.filter (fun p => (outside v p.flatten).isEmpty))

def prepare (p : Request) : Prepared := (header p.1 p.2,(blocks p.1 p.2).map (part p.1))

theorem mem_outside {v : Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ outside v r ↔ l ∈ r ∧ l.1 ≠ v := by simp [outside,eraseRow,List.mem_filter]

theorem mem_header_ext {q : Query} {v : Nat} {r : Clause Nat} :
    r ∈ (header q v).1 ↔ r ∈ q.1 ∧ outside v r = [] := by simp [header,List.mem_filter]

theorem mem_header_plan {q : Query} {v : Nat} {p : Plan} :
    p ∈ (header q v).2 ↔ p ∈ q.2 ∧ outside v p.flatten = [] := by simp [header,List.mem_filter]

private theorem empty_outside {v : Nat} {r : Clause Nat} (h : outside v r = []) {l : Literal Nat} (used : l ∈ r) :
    l.1 = v := by
  by_contra away
  have hit := mem_outside.mpr ⟨used,away⟩
  rw [h] at hit
  exact List.not_mem_nil hit

private theorem from_layout {q : Query} {v : Nat} {r : Clause Nat} (used : r ∈ scopes q) :
    outside v r ∈ layout q v := List.mem_map_of_mem used

private theorem active_private {q : Query} {v : Nat} {r : Clause Nat} {l : Literal Nat} (used : r ∈ scopes q)
    (hit : l ∈ r) (away : l.1 ≠ v) : l.1 ∈ Blocks.active (allNames (layout q v)) := by
  have seen := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨outside v r,from_layout used,l.2,mem_outside.mpr ⟨hit,away⟩⟩)
  exact Blocks.mem_active.mpr ⟨seen,seen⟩

theorem block_avoids_separator {q : Query} {v : Nat} {b : Names} (listed : b ∈ blocks q v) : v ∉ b := by
  intro hit
  have use := Blocks.block_scope (discover_mem.mp listed) hit
  obtain ⟨r,used,bit,belongs⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp use).1)
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
  exact (mem_outside.mp belongs).2 rfl

theorem private_covered {q : Query} {v : Nat} {r : Clause Nat} {l : Literal Nat} (used : r ∈ scopes q)
    (hit : l ∈ r) (away : l.1 ≠ v) : ∃ b ∈ blocks q v,l.1 ∈ b := by
  have live := active_private used hit away
  exact ⟨_,discover_mem.mpr (seed_catalogued live),seed_hit live⟩

theorem private_closed {q : Query} {v : Nat} {b : Names} (listed : b ∈ blocks q v) {r : Clause Nat}
    (used : r ∈ scopes q) (hits : ∃ l ∈ r,l.1 ∈ b) {l : Literal Nat} (seen : l ∈ r) (away : l.1 ≠ v) :
    l.1 ∈ b := by
  obtain ⟨w,here,inB⟩ := hits
  have privateHit : w.1 ≠ v := fun same =>
    block_avoids_separator listed (by simpa only [same] using inB)
  have selected : outside v r ∈ localRows (layout q v) b :=
    mem_local.mpr ⟨from_layout used,w,mem_outside.mpr ⟨here,privateHit⟩,inB⟩
  exact ClosedComponentSqueeze.components_closed listed selected (mem_outside.mpr ⟨seen,away⟩)

private theorem owner_at {q : Query} {v : Nat} {b : Names} (listed : b ∈ blocks q v) {r : Clause Nat}
    (used : r ∈ scopes q) {l : Literal Nat} (here : l ∈ r) (inside : l.1 ∈ b) :
    atSeed (allNames (layout q v)) l.1 = b := by
  have away : l.1 ≠ v := fun same => block_avoids_separator listed (by simpa only [same] using inside)
  have live := active_private used here away
  exact Blocks.overlap_equal (catalogue_ready (allNames (layout q v))) (seed_catalogued live)
    (discover_mem.mp listed) (seed_hit live) inside

theorem arms_count (q : Query) (v : Nat) : (prepare (q,v)).2.length ≤ (layout q v).numVars := by
  simpa [prepare,blocks] using (ClosedComponentSqueeze.components_count (layout q v)).2

private theorem zero_retain {f : CNF Nat} {lit : Literal Nat} (only : ∀ r ∈ f,outside lit.1 r = []) :
    ∀ row ∈ retain f lit,row = [] := by
  intro row hit
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hit
  exact only r (List.mem_filter.mp used).1

theorem header_exact (q : Query) (v : Nat) (b : Bool) (a : Assignment) :
    Holds (cut (header q v) (v,b)) a ↔ impossible (cut (header q v) (v,b)) = false := by
  constructor
  · intro good
    exact Bool.eq_false_iff.mpr fun bad => impossible_sound bad a good
  · intro live
    have notEmpty : (cut (header q v) (v,b)).1.any List.isEmpty = false ∧
        (cut (header q v) (v,b)).2.any List.isEmpty = false := by
      simpa only [impossible,Bool.or_eq_false_iff] using live
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r used
      have empty := zero_retain (f := (header q v).1) (lit := (v,b))
        (fun _ here => (mem_header_ext.mp here).2) r used
      have yes : (cut (header q v) (v,b)).1.any List.isEmpty = true :=
        List.any_eq_true.mpr ⟨r,used,List.isEmpty_iff.mpr empty⟩
      rw [notEmpty.1] at yes
      contradiction
    · intro p used
      have pNonempty : p ≠ [] := by
        intro eq
        have yes : (cut (header q v) (v,b)).2.any List.isEmpty = true :=
          List.any_eq_true.mpr ⟨p,used,List.isEmpty_iff.mpr eq⟩
        rw [notEmpty.2] at yes
        contradiction
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil p pNonempty
      obtain ⟨old,seen,eq⟩ := List.mem_map.mp used
      have orig : old ∈ (header q v).2 := seen
      rw [← eq] at hr
      have empty := zero_retain (f := old) (lit := opposite (v,b)) (fun t ht =>
        List.filter_eq_nil_iff.mpr (fun l hl => by
          have same := empty_outside (mem_header_plan.mp orig).2 (List.mem_flatten.mpr ⟨t,ht,hl⟩)
          simp [opposite,show l.1 = v from same])) r hr
      exact ⟨r,eq ▸ hr,by simp [empty]⟩

private theorem destination {q : Query} {v : Nat} {r : Clause Nat} (used : r ∈ scopes q) :
    outside v r = [] ∨ ∃ b ∈ blocks q v,∃ l ∈ r,l.1 ∈ b := by
  by_cases zero : outside v r = []
  · exact .inl zero
  · obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil (outside v r) zero
    obtain ⟨here,away⟩ := mem_outside.mp seen
    obtain ⟨b,listed,inside⟩ := private_covered used here away
    exact .inr ⟨b,listed,l,here,inside⟩

private theorem header_of_model {q : Query} {v : Nat} {a : Assignment} (model : Holds q a) :
    Holds (header q v) a :=
  ⟨(CNF.eval_eq_true_iff ..).mpr (fun r used =>
    (CNF.eval_eq_true_iff ..).mp model.1 r (mem_header_ext.mp used).1),
    fun p used => model.2 p (mem_header_plan.mp used).1⟩

theorem phase_glue {q : Query} {v : Nat} {bit : Bool}
    (ready : impossible (cut (header q v) (v,bit)) = false)
    (each : ∀ b ∈ blocks q v,∃ a,Holds (cut (part q b) (v,bit)) a) :
    ∃ a,Holds (cut q (v,bit)) a := by
  classical
  have chooseModel (b : Names) : ∃ a,b ∈ blocks q v → Holds (cut (part q b) (v,bit)) a := by
    by_cases listed : b ∈ blocks q v
    · obtain ⟨a,model⟩ := each b listed
      exact ⟨a,fun _ => model⟩
    · exact ⟨fun _ => false,fun used => (listed used).elim⟩
  choose model proper using chooseModel
  let a : Assignment := fun x => model (atSeed (allNames (layout q v)) x) x
  have fixedHeader : Holds (header q v) (patched a (v,bit)) :=
    (cut_exact ..).mp ((header_exact q v bit a).mpr ready)
  have fixedPart (b : Names) (listed : b ∈ blocks q v) : Holds (part q b) (patched (model b) (v,bit)) :=
    (cut_exact ..).mp (proper b listed)
  have read {b : Names} (listed : b ∈ blocks q v) {r : Clause Nat} (used : r ∈ scopes q)
      (hits : ∃ l ∈ r,l.1 ∈ b) {l : Literal Nat} (seen : l ∈ r) :
      l.eval (patched a (v,bit)) = l.eval (patched (model b) (v,bit)) := by
    by_cases same : l.1 = v
    · simp [Literal.eval,patched,same]
    · have eq := owner_at listed used seen (private_closed listed used hits seen same)
      simp [Literal.eval,patched,a,Function.update_of_ne same,eq]
  refine ⟨a,(cut_exact ..).mpr ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩⟩
  · intro r present
    have scope := exterior_scope present
    rcases destination (v := v) scope with zero | ⟨b,listed,hits⟩
    · exact (CNF.eval_eq_true_iff ..).mp fixedHeader.1 r (mem_header_ext.mpr ⟨present,zero⟩)
    · have yes := (CNF.eval_eq_true_iff ..).mp (fixedPart b listed).1 r (mem_local.mpr ⟨present,hits⟩)
      obtain ⟨l,seen,w⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,by
        simpa only [Literal.eval,beq_iff_eq] using
          (read listed scope hits seen).trans (show l.eval (patched (model b) (v,bit)) = true from
            by simpa only [Literal.eval,beq_iff_eq] using w)⟩
  · intro p present
    have scope := plan_scope present
    rcases destination (v := v) scope with zero | ⟨b,listed,hits⟩
    · exact fixedHeader.2 p (mem_header_plan.mpr ⟨present,zero⟩)
    · obtain ⟨r,inPlan,yes⟩ := (fixedPart b listed).2 p (mem_plan.mpr ⟨present,hits⟩)
      exact ⟨r,inPlan,fun l seen => (read listed scope hits (List.mem_flatten.mpr ⟨r,inPlan,seen⟩)).trans (yes l seen)⟩

theorem phase_exact (q : Query) (v : Nat) (bit : Bool) :
    (∃ a,Holds (cut q (v,bit)) a) ↔ impossible (cut (header q v) (v,bit)) = false ∧
      ∀ p ∈ (prepare (q,v)).2,∃ a,Holds (cut p (v,bit)) a := by
  constructor
  · rintro ⟨a,valid⟩
    have fixed := (cut_exact ..).mp valid
    refine ⟨(header_exact ..).mp ((cut_exact ..).mpr (header_of_model fixed)),?_⟩
    intro p used
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp used
    exact ⟨a,(cut_exact ..).mpr (part_of_model fixed b)⟩
  · rintro ⟨ready,each⟩
    exact phase_glue ready (fun b listed => each _ (List.mem_map_of_mem listed))

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator
