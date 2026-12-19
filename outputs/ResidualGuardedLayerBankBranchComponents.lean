import ResidualGuardedLayerBankBranchConflictSearch
import ResidualClosedComponentSqueeze

/-! The support of a whole existential choice is a single incidence row.
Only genuinely disjoint guarded subqueries can use independent branch caps. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows touches touches_iff mem_local)
open TwoTerminal.SignedIncidence.Components
  (discover_mem atSeed seed_hit seed_catalogued catalogue_ready)
open PhaseJoin.Cofactor
open ClosedComponentSqueeze (allNames)

set_option maxHeartbeats 1100000

def scopes (q : Query) : CNF Nat := q.1 ++ q.2.map List.flatten

def groups (q : Query) : List Names := ClosedComponentSqueeze.components (scopes q)

def part (q : Query) (b : Names) : Query :=
  (localRows q.1 b,q.2.filter (fun p => touches b p.flatten))

theorem mem_plan {q : Query} {b : Names} {p : Plan} :
    p ∈ (part q b).2 ↔ p ∈ q.2 ∧ ∃ l ∈ p.flatten,l.1 ∈ b := by
  simp [part,touches_iff]

theorem exterior_scope {q : Query} {r : Clause Nat} (used : r ∈ q.1) : r ∈ scopes q :=
  List.mem_append_left _ used

theorem plan_scope {q : Query} {p : Plan} (used : p ∈ q.2) : p.flatten ∈ scopes q :=
  List.mem_append_right _ (List.mem_map_of_mem used)

private theorem active_name {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (used : r ∈ f)
    (here : l ∈ r) : l.1 ∈ Blocks.active (allNames f) := by
  have appears := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,here⟩)
  exact Blocks.mem_active.mpr ⟨appears,appears⟩

theorem scope_covered {q : Query} {r : Clause Nat} (used : r ∈ scopes q) {l : Literal Nat} (here : l ∈ r) :
    ∃ b ∈ groups q,l.1 ∈ b := by
  have live := active_name used here
  exact ⟨_,discover_mem.mpr (seed_catalogued live),seed_hit live⟩

theorem scope_closed {q : Query} {b : Names} (listed : b ∈ groups q) {r : Clause Nat}
    (used : r ∈ scopes q) (hits : ∃ l ∈ r,l.1 ∈ b) : ∀ l ∈ r,l.1 ∈ b :=
  fun _ here => ClosedComponentSqueeze.components_closed listed (mem_local.mpr ⟨used,hits⟩) here

theorem groups_overlap {q : Query} {b c : Names} (hb : b ∈ groups q) (hc : c ∈ groups q) {v : Nat}
    (vb : v ∈ b) (vc : v ∈ c) : b = c :=
  Blocks.overlap_equal (catalogue_ready (allNames (scopes q))) (discover_mem.mp hb) (discover_mem.mp hc) vb vc

theorem group_count (q : Query) : (groups q).Nodup ∧ (groups q).length ≤ (scopes q).numVars :=
  ClosedComponentSqueeze.components_count (scopes q)

private theorem seed_eq {q : Query} {b : Names} (listed : b ∈ groups q) {r : Clause Nat}
    (used : r ∈ scopes q) {l : Literal Nat} (here : l ∈ r) (inside : l.1 ∈ b) :
    atSeed (allNames (scopes q)) l.1 = b := by
  have live := active_name used here
  exact groups_overlap (discover_mem.mpr (seed_catalogued live)) listed (seed_hit live) inside

theorem part_of_model {q : Query} {a : Assignment} (model : Holds q a) (b : Names) : Holds (part q b) a := by
  refine ⟨(CNF.eval_eq_true_iff ..).mpr (fun r used => ?_),fun p used => model.2 p (mem_plan.mp used).1⟩
  exact (CNF.eval_eq_true_iff ..).mp model.1 r (mem_local.mp used).1

theorem glue {q : Query} (live : impossible q = false)
    (each : ∀ b ∈ groups q,∃ a,Holds (part q b) a) : ∃ a,Holds q a := by
  classical
  have ready (b : Names) : ∃ a,b ∈ groups q → Holds (part q b) a := by
    by_cases used : b ∈ groups q
    · obtain ⟨a,model⟩ := each b used
      exact ⟨a,fun _ => model⟩
    · exact ⟨fun _ => false,fun hit => (used hit).elim⟩
  choose model model_valid using ready
  let a (v : Nat) := model (atSeed (allNames (scopes q)) v) v
  have notEmpty : q.1.any List.isEmpty = false ∧ q.2.any List.isEmpty = false := by
    simpa only [impossible,Bool.or_eq_false_iff] using live
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
  · intro r hr
    have used := exterior_scope hr
    cases r with
    | nil =>
      have hit : q.1.any List.isEmpty = true := List.any_eq_true.mpr ⟨[],hr,rfl⟩
      rw [notEmpty.1] at hit
      contradiction
    | cons u tail =>
      have head : u ∈ u::tail := List.mem_cons_self
      obtain ⟨b,listed,inside⟩ := scope_covered used head
      have hits : ∃ l ∈ u::tail,l.1 ∈ b := ⟨u,head,inside⟩
      have satisfied := (CNF.eval_eq_true_iff ..).mp (model_valid b listed).1 _ (mem_local.mpr ⟨hr,hits⟩)
      obtain ⟨l,here,yes⟩ := (Clause.eval_eq_true_iff ..).mp satisfied
      have eq := seed_eq listed used here (scope_closed listed used hits l here)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,here,by simpa only [Literal.eval,a,eq] using yes⟩
  · intro p hp
    cases h : p.flatten with
    | nil =>
      cases p with
      | nil =>
        have hit : q.2.any List.isEmpty = true := List.any_eq_true.mpr ⟨[],hp,rfl⟩
        rw [notEmpty.2] at hit
        contradiction
      | cons r tail =>
        have emptyRow : r = [] := (List.append_eq_nil_iff.mp h).1
        subst r
        exact ⟨[],List.mem_cons_self,by simp⟩
    | cons u tail =>
      have used := plan_scope hp
      have here : u ∈ p.flatten := by rw [h]; exact List.mem_cons_self
      obtain ⟨b,listed,inside⟩ := scope_covered used here
      have atB : ∃ l ∈ p.flatten,l.1 ∈ b := ⟨u,here,inside⟩
      obtain ⟨r,inPlan,all⟩ := (model_valid b listed).2 p (mem_plan.mpr ⟨hp,atB⟩)
      refine ⟨r,inPlan,fun l hl => ?_⟩
      have inFlat : l ∈ p.flatten := List.mem_flatten.mpr ⟨r,inPlan,hl⟩
      have eq := seed_eq listed used inFlat (scope_closed listed used atB l inFlat)
      simpa only [Literal.eval,a,eq] using all l hl

theorem holds_iff {q : Query} :
    (∃ a,Holds q a) ↔ impossible q = false ∧ ∀ b ∈ groups q,∃ a,Holds (part q b) a := by
  constructor
  · rintro ⟨a,valid⟩
    exact ⟨Bool.eq_false_iff.mpr (fun dead => impossible_sound dead a valid),
      fun b _ => ⟨a,part_of_model valid b⟩⟩
  · rintro ⟨good,all⟩
    exact glue good all

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components
