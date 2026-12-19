import ResidualSplitPathPairBoundaryCoverage
import ResidualSeedAutarkyClosure

/-! Combine all width exclusions witnessed by one implication trace before discovering a component. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary

open Cslib.Logic.PL
open TwoTerminal (Names outsideRows)
open TwoTerminal.SignedIncidence.Components (atSeed)

abbrev Lit := Literal Nat
abbrev Item := PairBoundary.Entry
abbrev Index := PairBoundary.Index
abbrev Context := SeedAutarky.Context × (Index × Names)

def setup (f : CNF Nat) : Context :=
  (SeedAutarky.setup f,PairBoundary.index f,f.distinctVars)

def tracedPair (ns : Names) (e : Item) : Bool :=
  ns.contains e.1.1 && ns.contains e.1.2

def isThird (e : Item) (v : Nat) : Bool := v != e.1.1 && v != e.1.2

def thirds (e : Item) : Names := e.2.filter (isThird e)

def excluded (t : Index) (ns : Names) : Names :=
  (t.filter (tracedPair ns)).flatMap thirds

def keep (vs : Names) (no : Names) : Names := vs.filter fun v => !no.contains v

def mask (vs : Names) (t : Index) (ns : Names) : Names := keep vs (excluded t ns)

def component (ctx : Context) (p : Lit) : Names :=
  let trace := SeedAutarky.traceOn ctx.1 p
  if SeedAutarky.clash trace then []
  else atSeed (ctx.1.1,mask ctx.2.2 ctx.2.1 (SeedAutarky.markNames trace)) p.1

def regions (f : CNF Nat) : List Names :=
  let ctx := setup f
  (ctx.1.2.map (component ctx)).dedup

def selected (f : CNF Nat) : List Names := (regions f).filter (passes f)

def erasedNames (f : CNF Nat) : Names := (selected f).flatten

def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

theorem excluded_exact {f : CNF Nat} {ns : Names} {w : Nat} :
    w ∈ excluded (PairBoundary.index f) ns ↔ ∃ u ∈ ns, ∃ v ∈ ns,
      PairBoundary.containsThird (PairBoundary.index f) (u,v) w = true := by
  constructor
  · intro h
    obtain ⟨⟨⟨u,v⟩,vs⟩,used,found⟩ := List.mem_flatMap.mp h
    obtain ⟨indexed,test⟩ := List.mem_filter.mp used
    have ⟨hu,hv⟩ : u ∈ ns ∧ v ∈ ns := by simpa [tracedPair,Bool.and_eq_true] using test
    obtain ⟨inRow,distinct⟩ := List.mem_filter.mp found
    have ⟨wu,wv⟩ : w ≠ u ∧ w ≠ v := by simpa [isThird,Bool.and_eq_true] using distinct
    obtain ⟨r,hr,rfl,atU,atV,order⟩ := PairBoundary.index_exact.mp indexed
    exact ⟨u,hu,v,hv,PairBoundary.third_exact.mpr ⟨wu,wv,order,r,hr,atU,atV,inRow⟩⟩
  · rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨wu,wv,order,r,hr,atU,atV,inRow⟩ := PairBoundary.third_exact.mp h
    refine List.mem_flatMap.mpr ⟨((u,v),r.map Prod.fst),List.mem_filter.mpr ⟨?_,?_⟩,
      List.mem_filter.mpr ⟨inRow,?_⟩⟩
    · exact PairBoundary.index_exact.mpr ⟨r,hr,rfl,atU,atV,order⟩
    · simp [tracedPair,hu,hv]
    · simp [isThird,wu,wv]

theorem mem_mask {vs ns : Names} {t : Index} {v : Nat} :
    v ∈ mask vs t ns ↔ v ∈ vs ∧ v ∉ excluded t ns := by
  simp [mask,keep]

theorem component_count (f : CNF Nat) : (regions f).length ≤ 2 * f.numVars := by
  have h := (List.dedup_sublist ((setup f).1.2.map (component (setup f)))).length_le
  simpa [regions,setup,SeedAutarky.setup,
    PinSummary.ExteriorScope.GuardImplicationTable.vertices_size,Nat.two_mul] using h

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ h => internal_free (passes_iff.mp (List.mem_filter.mp h).2).2) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

theorem erase_sublist (f : CNF Nat) : (erase f).Sublist f := List.filter_sublist

def attempt (f : CNF Nat) : Option Bool :=
  (PairBoundary.attempt f).elim (PairBoundary.attempt (erase f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : PairBoundary.attempt f = some b) :
    attempt f = some b := by simp [attempt,hit]

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : PairBoundary.attempt f with
  | some _ => exact PairBoundary.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    have next : PairBoundary.attempt (erase f) = some b := by simpa [attempt,old] using hit
    exact (PairBoundary.attempt_sound next).trans (erase_sat f)

theorem attempt_of_erased_reject {f : CNF Nat}
    (h : PairBoundary.attempt (erase f) = some false) : attempt f = some false := by
  cases old : PairBoundary.attempt f with
  | none => simpa [attempt,old] using h
  | some b =>
    cases b with
    | false => exact attempt_extends old
    | true =>
      have sat := (erase_sat f).mpr ((PairBoundary.attempt_sound old).mp rfl)
      exact Bool.noConfusion ((PairBoundary.attempt_sound h).mpr sat)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary
