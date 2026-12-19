import ResidualSplitPathSeedBoundaryCoverage

/-! Feed width exclusions back into the signed obligations of a touched clause. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback

open Cslib.Logic.PL
open TwoTerminal (Names outsideRows)
open TwoTerminal.SignedIncidence.Components (atSeed)
open SeedAutarky (Marks markNames trigger)
open SeedBoundary (Context excluded)

abbrev Lit := Literal Nat

def forced (seen : Marks) (out : Names) (q : Lit) (r : Clause Nat) : Bool :=
  r.contains q && trigger seen r &&
    r.all (fun l => l == q || seen.contains l.negate || out.contains l.1)

def outside (ctx : Context) (seen : Marks) : Names := excluded ctx.2.1 (markNames seen)

def grow (ctx : Context) (seen : Marks) : Marks :=
  let out := outside ctx seen
  ctx.1.2.filter fun q => seen.contains q || ctx.1.1.any (forced seen out q)

def initial (ctx : Context) (p : Lit) : Marks := ctx.1.2.filter (· == p)

def close (ctx : Context) (p : Lit) : Marks := (grow ctx)^[ctx.1.2.length] (initial ctx p)

def impossible (ctx : Context) (seen : Marks) : Bool :=
  SeedAutarky.clash seen || (markNames seen).any (outside ctx seen).contains

def component (ctx : Context) (p : Lit) : Names :=
  let seen := close ctx p
  if impossible ctx seen then []
  else atSeed (ctx.1.1,SeedBoundary.mask ctx.2.2 ctx.2.1 (markNames seen)) p.1

def regions (f : CNF Nat) : List Names :=
  let ctx := SeedBoundary.setup f
  (ctx.1.2.map (component ctx)).dedup

def selected (f : CNF Nat) : List Names := (regions f).filter (passes f)

def erasedNames (f : CNF Nat) : Names := (selected f).flatten

def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

theorem forced_exact {seen : Marks} {out : Names} {q : Lit} {r : Clause Nat} :
    forced seen out q r = true ↔ q ∈ r ∧ trigger seen r = true ∧
      ∀ l ∈ r,(l = q ∨ l.negate ∈ seen) ∨ l.1 ∈ out := by
  simp [forced,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,and_assoc]

theorem grow_mem {ctx : Context} {seen : Marks} {q : Lit} :
    q ∈ grow ctx seen ↔ q ∈ ctx.1.2 ∧
      (q ∈ seen ∨ ∃ r ∈ ctx.1.1,forced seen (outside ctx seen) q r = true) := by
  simp [grow,List.any_eq_true,Bool.or_eq_true]

theorem grow_sublist (ctx : Context) (seen : Marks) : (grow ctx seen).Sublist ctx.1.2 :=
  List.filter_sublist

theorem close_count (f : CNF Nat) : (regions f).length ≤ 2 * f.numVars := by
  have h := (List.dedup_sublist ((SeedBoundary.setup f).1.2.map (component (SeedBoundary.setup f)))).length_le
  simpa [regions,SeedBoundary.setup,SeedAutarky.setup,
    PinSummary.ExteriorScope.GuardImplicationTable.vertices_size,Nat.two_mul] using h

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ h => internal_free (passes_iff.mp (List.mem_filter.mp h).2).2) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

theorem erase_sublist (f : CNF Nat) : (erase f).Sublist f := List.filter_sublist

def attempt (f : CNF Nat) : Option Bool :=
  (SeedBoundary.attempt f).elim (SeedBoundary.attempt (erase f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : SeedBoundary.attempt f = some b) :
    attempt f = some b := by simp [attempt,hit]

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : SeedBoundary.attempt f with
  | some _ => exact SeedBoundary.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    have next : SeedBoundary.attempt (erase f) = some b := by simpa [attempt,old] using hit
    exact (SeedBoundary.attempt_sound next).trans (erase_sat f)

theorem attempt_of_erased_reject {f : CNF Nat}
    (h : SeedBoundary.attempt (erase f) = some false) : attempt f = some false := by
  cases old : SeedBoundary.attempt f with
  | none => simpa [attempt,old] using h
  | some b =>
    cases b with
    | false => exact attempt_extends old
    | true =>
      have sat := (erase_sat f).mpr ((SeedBoundary.attempt_sound old).mp rfl)
      exact Bool.noConfusion ((SeedBoundary.attempt_sound h).mpr sat)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback
