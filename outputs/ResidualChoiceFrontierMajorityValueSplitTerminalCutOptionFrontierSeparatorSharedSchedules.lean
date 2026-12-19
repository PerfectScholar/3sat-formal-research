import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGuardedContextNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.SharedSchedules

open SignedSharing (Form)
open Cslib.Logic.PL

set_option maxHeartbeats 1600000

abbrev Job := List Nat × Form
abbrev Plan := List (List Bool × Bool)
abbrev Table := List (List Nat × Plan)

def jobs (d : Shared.Layout) : List Job :=
  (GuardedContext.wideBodies d).map fun f => (LocalScope.scope d.2.1 f,f)

theorem scope_eq_of_occurrences {ks : List Nat} {left right : Form}
    (same : ∀ x ∈ ks, x ∈ Pivot.names left ↔ x ∈ Pivot.names right) :
    LocalScope.scope ks left = LocalScope.scope ks right := by
  unfold LocalScope.scope
  apply List.filter_congr
  intro x used
  apply Bool.eq_iff_iff.mpr
  simpa using same x used

def fits (ns : List Nat) : Bool := ns.length ≤ 3

def requested (todo : List Job) : List (List Nat) := (todo.map Prod.fst).filter fits

def keys (todo : List Job) : List (List Nat) := (requested todo).dedup

def plans (base : CNF Nat) (scopes : List (List Nat)) : Table :=
  scopes.map fun ns => (ns,PatternGuard.schedule 3 base ns)

def lookup (table : Table) (ns : List Nat) : Option Plan :=
  (table.find? fun p => p.1 == ns).map Prod.snd

theorem lookup_exact (base : CNF Nat) {scopes : List (List Nat)} {ns : List Nat}
    (used : ns ∈ scopes) : lookup (plans base scopes) ns = some (PatternGuard.schedule 3 base ns) := by
  induction scopes with
  | nil => exact (List.not_mem_nil used).elim
  | cons first rest ih =>
    by_cases same : first = ns
    · subst first
      simp [lookup,plans]
    · have later : ns ∈ rest := (List.mem_cons.mp used).resolve_left (Ne.symm same)
      simpa [lookup,plans,List.find?_cons,beq_iff_eq,same] using ih later

def report (cap : Nat) (pins : Ports.Ends) (table : Table) (job : Job) : Option (CNF Nat) :=
  if fits job.1 then (lookup table job.1).bind (PatternGuard.run cap (job.2,pins) job.1)
  else none

theorem report_eq (cap : Nat) (pins : Ports.Ends) (base : CNF Nat) {todo : List Job}
    {job : Job} (used : job ∈ todo) :
    report cap pins (plans base (keys todo)) job =
      if job.1.length ≤ 3 then PatternGuard.run cap (job.2,pins) job.1 (PatternGuard.schedule 3 base job.1)
      else none := by
  by_cases ok : job.1.length ≤ 3
  · have needed : job.1 ∈ keys todo := List.mem_dedup.mpr
      (List.mem_filter.mpr ⟨List.mem_map_of_mem used,show fits job.1 = true from decide_eq_true ok⟩)
    have exactPlan := lookup_exact base needed
    simp [report,fits,ok,exactPlan]
  · simp [report,fits,ok]

def reports (cap : Nat) (pins : Ports.Ends) (base : CNF Nat) (todo : List Job) : List (Option (CNF Nat)) :=
  let table := plans base (keys todo)
  todo.map (report cap pins table)

theorem reports_eq (cap : Nat) (d : Shared.Layout) (base : CNF Nat) :
    reports cap d.1 base (jobs d) = (GuardedContext.wideBodies d).map (PatternGuard.compilePiece 3 cap base d.1 d.2.1) := by
  unfold reports jobs
  rw [List.map_map]
  apply List.map_congr_left
  intro f used
  exact report_eq cap d.1 base (List.mem_map_of_mem used)

def expand (cap : Nat) (d : Shared.Layout) (base : CNF Nat) : Option (CNF Nat) :=
  Binary.assemble d.1 (some base :: (d.2.2.1.map (GroundContext.formReport d.1) ++ reports cap d.1 base (jobs d)))

theorem expand_eq (cap : Nat) (d : Shared.Layout) (base : CNF Nat) :
    expand cap d base = GuardedContext.expand cap d base := by
  rw [expand,reports_eq]
  rfl

def run (cap : Nat) (d : Shared.Layout) : Option (CNF Nat) :=
  (GuardedContext.seed cap d).bind (expand cap d)

def compile (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  run cap (Shared.layout q (boundaryNames q candidates))

def solve (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compile cap q candidates).bind GroundContext.answer

theorem solve_eq (cap : Nat) (q : Query) (candidates : List Nat) :
    solve cap q candidates = GuardedContext.solve cap q candidates := by
  have same : expand cap = GuardedContext.expand cap := funext fun d => funext (expand_eq cap d)
  unfold solve compile run GuardedContext.solve GuardedContext.compile GuardedContext.run
  rw [same]

theorem solve_sound {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solve cap q candidates = some b) : b = true ↔ Pinned q :=
  GuardedContext.solve_sound (by simpa only [solve_eq] using hit)

def checkCount (scopes : List (List Nat)) : Nat := (scopes.map fun ns => (casesAt 3 ns).length).sum

theorem checkCount_le (todo : List Job) : checkCount (keys todo) ≤ checkCount (requested todo) :=
  List.Sublist.sum_le_sum ((List.dedup_sublist _).map _) (fun _ _ => Nat.zero_le _)

theorem checkCount_bound (todo : List Job) : checkCount (keys todo) ≤ 8 * (keys todo).length := by
  have fit : ∀ ns ∈ keys todo, ns.length ≤ 3 := by
    intro ns used
    have chosen := (List.mem_filter.mp (List.mem_dedup.mp used)).2
    exact of_decide_eq_true chosen
  generalize eq : keys todo = scopes at fit ⊢
  clear eq
  induction scopes with
  | nil => simp [checkCount]
  | cons ns rest ih =>
    rw [checkCount,List.map_cons,List.sum_cons]
    have rows := assignments_count (fit ns List.mem_cons_self)
    have eight : (casesAt 3 ns).length ≤ 8 := rows.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (fit ns List.mem_cons_self))
    have later : checkCount rest ≤ 8 * rest.length := ih (fun s hs => fit s (List.mem_cons_of_mem _ hs))
    change (casesAt 3 ns).length + checkCount rest ≤ 8 * (rest.length + 1)
    omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.SharedSchedules
