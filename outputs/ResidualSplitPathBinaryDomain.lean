import ResidualSplitPathBranchAgreementSound
import ResidualScopeGuardAnchorChainNative
import ResidualScopeGuardImplicationTableNative

/-! Keep domain membership separate from the two ways of paying a clause. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names outsideRows)
open BranchAgreement (Lit Facts mark ban)
open CanonicalResidual.PinSummary.ExteriorScope

def present (v : Nat) (b : Bool) : Lit := (3*v,b)
def paid (l : Lit) (b : Bool) : Lit := (3*l.1 + (if l.2 then 2 else 1),b)

def links (v : Nat) : CNF Nat :=
  [[paid (v,false) false,present v true],
   [paid (v,true) false,present v true],
   [paid (v,false) false,paid (v,true) false],
   [present v false,paid (v,false) true,paid (v,true) true]]

def obligations (r : Clause Nat) : CNF Nat :=
  let pay := r.map (paid · true)
  r.map fun l => present l.1 false :: pay

def widths (r : Clause Nat) : CNF Nat :=
  if r.length == 3 then [r.map (fun l => present l.1 false)] else []

def compile (f : CNF Nat) : CNF Nat :=
  f.distinctVars.flatMap links ++ f.flatMap (fun r => obligations r ++ widths r)

def pinsOf (e : BranchAgreement.Fact) : Clause Nat :=
  if e.1 then [present e.2.1 false,paid (e.2.1,false) false,paid (e.2.1,true) false]
  else [present e.2.1 true,paid e.2 true,paid e.2.negate false]

def condition (code : CNF Nat) (facts : Facts) : CNF Nat :=
  GuardAnchorChain.condition (code,facts.flatMap pinsOf)

def frame (code : CNF Nat) (facts : Facts) : CNF Nat :=
  (condition code facts).filter fun r => decide (r.length ≤ 2)

def dead (code : CNF Nat) (facts : Facts) : Bool :=
  (GuardImplicationTable.build (frame code facts)).1

def candidateDead (ctx : SeedBoundary.Context) (code : CNF Nat) (facts : Facts) (l : Lit) : Bool :=
  dead code (BranchAgreement.split ctx facts l)

def omissions (ctx : SeedBoundary.Context) (code : CNF Nat) (s : Facts) : Names :=
  ctx.2.2.filter fun v => candidateDead ctx code s (v,false) && candidateDead ctx code s (v,true)

def augment (ctx : SeedBoundary.Context) (code : CNF Nat) (s : Facts) : Facts :=
  s ++ (omissions ctx code s).map ban

def close (ctx : SeedBoundary.Context) (code : CNF Nat) (p : Lit) : Facts :=
  augment ctx code (BranchAgreement.close ctx p)

def decode (f : CNF Nat) (a : Nat → Bool) : Names :=
  f.distinctVars.filter fun v => a (present v true).1

def region (ctx : SeedBoundary.Context) (code : CNF Nat) (p : Lit) : Names :=
  let facts := close ctx code p
  let low := frame code facts
  let chosen := TwoSAT.chosenLiterals low
  let scope := decode ctx.1.1 (fun v => chosen.contains (v,true))
  if scope.contains p.1 then scope else []

def regions (f : CNF Nat) : List Names :=
  let ctx := SeedBoundary.setup f
  let code := compile f
  (ctx.1.2.map (region ctx code)).dedup

def selected (f : CNF Nat) : List Names := (regions f).filter (passes f)
def erasedNames (f : CNF Nat) : Names := (selected f).flatten
def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

theorem frame_width (code : CNF Nat) (facts : Facts) : ∀ r ∈ frame code facts, r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem dead_exact (code : CNF Nat) (facts : Facts) :
    dead code facts = true ↔ ¬ (frame code facts).Satisfiable :=
  GuardImplicationTable.conflict_exact (frame_width code facts)

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ h => internal_free (passes_iff.mp (List.mem_filter.mp h).2).2) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

def attempt (f : CNF Nat) : Option Bool :=
  (BranchAgreement.attempt f).elim (BranchAgreement.attempt (erase f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : BranchAgreement.attempt f = some b) :
    attempt f = some b := by simp [attempt,hit]

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : BranchAgreement.attempt f with
  | some _ => exact BranchAgreement.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    have next : BranchAgreement.attempt (erase f) = some b := by simpa [attempt,old] using hit
    exact (BranchAgreement.attempt_sound next).trans (erase_sat f)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
