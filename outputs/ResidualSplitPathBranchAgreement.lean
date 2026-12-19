import ResidualSplitPathSeedFeedbackCoverage

/-! Keep signed marks and width exclusions common to all viable ways to pay a touched row. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement

open Cslib.Logic.PL
open TwoTerminal (Names outsideRows)
open TwoTerminal.SignedIncidence.Components (atSeed)
open SeedAutarky (Marks markNames trigger)
open SeedBoundary (Context keep)

abbrev Lit := Literal Nat
abbrev Fact := Bool × Lit
abbrev Facts := List Fact
abbrev Entry := Lit × Option Facts
abbrev Table := List Entry

def mark (l : Lit) : Fact := (false,l)
def ban (v : Nat) : Fact := (true,(v,false))

def roster (vs : Names) : Facts :=
  vs.flatMap fun v => [ban v,mark (v,false),mark (v,true)]

def chosen (s : Facts) : Marks := (s.filter fun e => !e.1).map Prod.snd

def forbidden (s : Facts) : Names := (s.filter Prod.fst).map fun e => e.2.1

def exposed (ctx : Context) (s : Facts) : Names :=
  forbidden s ++ SeedFeedback.outside ctx (chosen s)

def forced (f : CNF Nat) (marks : Marks) (out : Names) (e : Fact) : Bool :=
  if e.1 then out.contains e.2.1 else f.any (SeedFeedback.forced marks out e.2)

def grow (ctx : Context) (s : Facts) : Facts :=
  let marks := chosen s
  let out := exposed ctx s
  (roster ctx.2.2).filter fun e => s.contains e || forced ctx.1.1 marks out e

def tick (step : Facts → Facts) (state : Bool × Facts) : Bool × Facts :=
  if state.1 then state else
    let next := step state.2
    (next == state.2,next)

def run (step : Facts → Facts) (n : Nat) (s : Facts) : Facts :=
  ((tick step)^[n] (false,s)).2

theorem run_eq (step : Facts → Facts) (n : Nat) (s : Facts) : run step n s = step^[n] s := by
  have next (old : Bool × Facts) (stable : old.1 = true → step old.2 = old.2) :
      (tick step old).2 = step old.2 ∧ ((tick step old).1 = true → step (tick step old).2 = (tick step old).2) := by
    by_cases done : old.1 = true
    · rw [tick,ite_eq_left done]
      exact ⟨(stable done).symm,stable⟩
    · rw [tick,ite_eq_right done]
      refine ⟨rfl,fun h => ?_⟩
      have eq : step old.2 = old.2 := beq_iff_eq.mp h
      exact congrArg step eq
  have each (n : Nat) :
      let old := (tick step)^[n] (false,s)
      old.2 = step^[n] s ∧ (old.1 = true → step old.2 = old.2) := by
    induction n with
    | zero => exact ⟨rfl,by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(next _ ih.2).1.trans (congrArg step ih.1),(next _ ih.2).2⟩
  exact (each n).1

def split (ctx : Context) (s : Facts) (l : Lit) : Facts :=
  run (grow ctx) (roster ctx.2.2).length (mark l :: s)

def impossible (s : Facts) : Bool :=
  SeedAutarky.clash (chosen s) || (markNames (chosen s)).any (forbidden s).contains

def branch (ctx : Context) (s : Facts) (l : Lit) : Option Facts :=
  let result := split ctx s l
  if impossible result then none else some result

def options (ctx : Context) (s : Facts) : Marks :=
  let touched := ctx.1.1.filter (trigger (chosen s))
  ctx.1.2.filter fun l => touched.any (·.contains l)

def table (ctx : Context) (s : Facts) : Table :=
  (options ctx s).map fun l => (l,branch ctx s l)

def read (t : Table) (l : Lit) : Option Facts := ((t.find? fun e => e.1 == l).map Prod.snd).getD none

def common (t : Table) (e : Fact) (r : Clause Nat) : Bool :=
  r.all fun l => (read t l).elim true (·.contains e)

def share (ctx : Context) (s : Facts) : Facts :=
  let t := table ctx s
  let seen := chosen s
  (roster ctx.2.2).filter fun e => s.contains e ||
    ctx.1.1.any (fun r => trigger seen r && common t e r)

def initial (ctx : Context) (p : Lit) : Facts :=
  (roster ctx.2.2).filter (· == mark p)

def close (ctx : Context) (p : Lit) : Facts :=
  run (share ctx) (roster ctx.2.2).length (initial ctx p)

def component (ctx : Context) (p : Lit) : Names :=
  let facts := close ctx p
  if impossible facts then []
  else atSeed (ctx.1.1,keep ctx.2.2 (exposed ctx facts)) p.1

def regions (f : CNF Nat) : List Names :=
  let ctx := SeedBoundary.setup f
  (ctx.1.2.map (component ctx)).dedup

def selected (f : CNF Nat) : List Names := (regions f).filter (passes f)

def erasedNames (f : CNF Nat) : Names := (selected f).flatten

def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

theorem mem_roster {vs : Names} {l : Lit} :
    mark l ∈ roster vs ↔ l.1 ∈ vs := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [roster,mark,ban,List.mem_flatMap]

theorem mem_chosen {s : Facts} {l : Lit} : l ∈ chosen s ↔ mark l ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨b,p⟩,used,rfl⟩ := List.mem_map.mp h
    obtain ⟨inS,off⟩ := List.mem_filter.mp used
    cases b <;> simp_all [mark]
  · intro h
    exact List.mem_map.mpr ⟨mark l,List.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem mem_options {ctx : Context} {s : Facts} {l : Lit} :
    l ∈ options ctx s ↔ l ∈ ctx.1.2 ∧
      ∃ r ∈ ctx.1.1, trigger (chosen s) r = true ∧ l ∈ r := by
  simp [options,List.any_eq_true]

theorem grow_sublist (ctx : Context) (s : Facts) : (grow ctx s).Sublist (roster ctx.2.2) :=
  List.filter_sublist

theorem share_sublist (ctx : Context) (s : Facts) : (share ctx s).Sublist (roster ctx.2.2) :=
  List.filter_sublist

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ h => internal_free (passes_iff.mp (List.mem_filter.mp h).2).2) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

def attempt (f : CNF Nat) : Option Bool :=
  (SeedFeedback.attempt f).elim (SeedFeedback.attempt (erase f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : SeedFeedback.attempt f = some b) :
    attempt f = some b := by simp [attempt,hit]

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : SeedFeedback.attempt f with
  | some _ => exact SeedFeedback.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    have next : SeedFeedback.attempt (erase f) = some b := by simpa [attempt,old] using hit
    exact (SeedFeedback.attempt_sound next).trans (erase_sat f)

theorem attempt_of_erased_reject {f : CNF Nat}
    (h : SeedFeedback.attempt (erase f) = some false) : attempt f = some false := by
  cases old : SeedFeedback.attempt f with
  | none => simpa [attempt,old] using h
  | some b =>
    cases b with
    | false => exact attempt_extends old
    | true =>
      have sat := (erase_sat f).mpr ((SeedFeedback.attempt_sound old).mp rfl)
      exact Bool.noConfusion ((SeedFeedback.attempt_sound h).mpr sat)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement
