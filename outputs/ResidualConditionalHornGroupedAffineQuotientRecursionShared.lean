import ResidualConditionalHornGroupedAffineQuotientRecursion

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

abbrev Job := Row × Option Bool × Rows
abbrev Jobs := List Job
abbrev Entry := Rows × Option Bool
abbrev Table := List Entry

def classify (p : Input) : Jobs :=
  p.2.2.map (fun g =>
    let board := summary p.1 (g.2 ++ p.2.1)
    (g.1,inspectBoard board,board.2))

def needsAnswer (j : Job) : Bool := j.2.1 == none

def pending (jobs : Jobs) : List Rows :=
  (jobs.filter needsAnswer).map (fun j => j.2.2)

def keys (jobs : Jobs) : List Rows := (pending jobs).dedup

theorem key_iff {jobs : Jobs} {board : Rows} :
    board ∈ keys jobs ↔ ∃ j ∈ jobs, j.2.1 = none ∧ j.2.2 = board := by
  constructor
  · intro present
    obtain ⟨j,kept,eq⟩ := List.mem_map.mp (List.mem_dedup.mp present)
    obtain ⟨used,test⟩ := List.mem_filter.mp kept
    exact ⟨j,used,beq_iff_eq.mp test,eq⟩
  · rintro ⟨j,used,unresolved,decoded⟩
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨used,beq_iff_eq.mpr unresolved⟩,decoded⟩)

def answerTable (ask : Rows → Option Bool) (jobs : Jobs) : Table :=
  (keys jobs).map (fun board => (board,ask board))

theorem table_keys (ask : Rows → Option Bool) (jobs : Jobs) :
    (answerTable ask jobs).map Prod.fst = keys jobs := by
  unfold answerTable
  rw [List.map_map]
  exact List.map_id _

theorem table_count_once {ask : Rows → Option Bool} {jobs : Jobs} {board : Rows}
    (used : board ∈ pending jobs) : ((answerTable ask jobs).map Prod.fst).count board = 1 := by
  rw [table_keys]
  exact List.count_eq_one_of_mem (List.nodup_dedup _) (List.mem_dedup.mpr used)

theorem table_length_le (ask : Rows → Option Bool) (jobs : Jobs) :
    (answerTable ask jobs).length ≤ (pending jobs).length := by
  unfold answerTable
  rw [List.length_map]
  exact (List.dedup_sublist _).length_le

def lookup (book : Table) (board : Rows) : Option Bool :=
  ((book.find? (fun e => e.1 == board)).map Prod.snd).getD none

theorem lookup_answer {ask : Rows → Option Bool} {jobs : Jobs} {board : Rows}
    (used : board ∈ keys jobs) : lookup (answerTable ask jobs) board = ask board := by
  let book := answerTable ask jobs
  let matchKey := fun e : Entry => e.1 == board
  have found : (book.find? matchKey).isSome = true :=
    List.find?_isSome.mpr ⟨(board,ask board),List.mem_map_of_mem used,beq_iff_eq.mpr rfl⟩
  change ((book.find? matchKey).map Prod.snd).getD none = ask board
  cases located : book.find? matchKey with
  | none => simp [located] at found
  | some entry =>
    have inBook : entry ∈ answerTable ask jobs := List.mem_of_find?_eq_some located
    have same : entry.1 = board := beq_iff_eq.mp (List.find?_some (p := matchKey) located)
    obtain ⟨other,_,rfl⟩ := List.mem_map.mp inBook
    change other = board at same
    subst other
    rfl

def replay (book : Table) (j : Job) : Row × Option Bool :=
  (j.1,j.2.1.orElse (fun _ => lookup book j.2.2))

private theorem replay_eq (ask : Rows → Option Bool) {jobs : Jobs} {j : Job}
    (listed : j ∈ jobs) :
    replay (answerTable ask jobs) j = (j.1,j.2.1.orElse (fun _ => ask j.2.2)) := by
  cases first : j.2.1 with
  | none =>
    have used : j.2.2 ∈ keys jobs := key_iff.mpr ⟨j,listed,first,rfl⟩
    simp only [replay,first,Option.orElse_none,lookup_answer used]
  | some b => simp only [replay,first,Option.orElse_some]

def batch (ask : Rows → Option Bool) (jobs : Jobs) : Votes :=
  let book := answerTable ask jobs
  jobs.map (replay book)

theorem batch_eq (ask : Rows → Option Bool) (jobs : Jobs) :
    batch ask jobs = jobs.map (fun j => (j.1,j.2.1.orElse (fun _ => ask j.2.2))) :=
  List.map_congr_left (fun _ used => replay_eq ask used)

def NullTranscriptDetermines (jobs : Jobs) (seen : List Rows) : Prop :=
  ∀ ask : Rows → Option Bool, Sound ask →
    (∀ board ∈ seen, ask board = none) →
    batch ask jobs = batch (fun _ => none) jobs

theorem null_transcript_exact {jobs : Jobs} {seen : List Rows} :
    NullTranscriptDetermines jobs seen ↔ keys jobs ⊆ seen := by
  constructor
  · intro transcript board needed
    classical
    by_contra missing
    let value := decide board.Satisfiable
    let mark := fun candidate : Rows => if candidate = board then some value else none
    have correct : value = true ↔ board.Satisfiable := decide_eq_true_iff
    have safe : Sound mark := by
      intro candidate b hit
      by_cases equal : candidate = board
      · subst candidate
        have same : value = b := Option.some.inj (by simpa [mark] using hit)
        rw [← same]
        exact correct
      · simp [mark,equal] at hit
    have empty : ∀ other ∈ seen, mark other = none := by
      intro other queried
      have apart : other ≠ board := fun eq => missing (eq ▸ queried)
      exact ite_eq_right apart
    have same := transcript mark safe empty
    obtain ⟨j,listed,first,eq⟩ := key_iff.mp needed
    rw [batch_eq,batch_eq] at same
    have clash := congrArg Prod.snd ((List.map_inj_left.mp same) j listed)
    simp [first,eq,mark] at clash
  · intro covers ask _ empty
    rw [batch_eq,batch_eq]
    apply List.map_congr_left
    intro j listed
    cases first : j.2.1 with
    | none =>
      have needed : j.2.2 ∈ keys jobs := key_iff.mpr ⟨j,listed,first,rfl⟩
      simp only [Option.orElse_none,empty _ (covers needed)]
    | some b => simp only [Option.orElse_some]

theorem necessary_queries {jobs : Jobs} {seen : List Rows} (determines : NullTranscriptDetermines jobs seen) :
    (keys jobs).length ≤ seen.length :=
  (List.nodup_dedup _).length_le_of_subset (null_transcript_exact.mp determines)

def scan (ask : Rows → Option Bool) (p : Input) : Votes :=
  batch ask (classify p)

attribute [local irreducible] summary inspectBoard in
theorem scan_eq (ask : Rows → Option Bool) (p : Input) :
    scan ask p = scanWith ask p := by
  unfold scan
  rw [batch_eq]
  simp only [classify,scanWith,List.map_map]
  rfl

def start (ask : Rows → Option Bool) (f keys : Rows) : Option Bool :=
  if TwoSAT.solve (binary f ++ keys) then some true else conclude (scan ask (agenda f keys))

theorem start_eq (ask : Rows → Option Bool) (f keys : Rows) :
    start ask f keys = HeadCover.start ask f keys := by
  simp only [start,HeadCover.start,scan_eq]

def attemptWith (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then start ask f (selected f) else none

theorem attempt_eq (ask : Rows → Option Bool) (f : Rows) :
    attemptWith ask f = HeadCover.attemptWith ask f := by
  simp only [attemptWith,HeadCover.attemptWith,start_eq]

def run : Nat → Rows → Option Bool
  | 0 => attemptWith (fun _ => none)
  | n+1 => attemptWith (run n)

attribute [local irreducible] attemptWith HeadCover.attemptWith in
theorem run_eq (n : Nat) : run n = Recursion.run n := by
  induction n with
  | zero =>
    funext f
    exact attempt_eq (fun _ => none) f
  | succ n ih =>
    funext f
    change attemptWith (run n) f = HeadCover.attemptWith (Recursion.run n) f
    rw [attempt_eq,ih]

def solve (f : Rows) : Bool := (run (rank f) f).getD false

theorem solve_eq (f : Rows) : solve f = Recursion.solve f := by
  simp only [solve,Recursion.solve,run_eq]

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := by
  rw [solve_eq]
  exact Recursion.solve_exact f

#print axioms key_iff
#print axioms table_count_once
#print axioms table_length_le
#print axioms lookup_answer
#print axioms null_transcript_exact
#print axioms necessary_queries
#print axioms scan_eq
#print axioms run_eq
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared
