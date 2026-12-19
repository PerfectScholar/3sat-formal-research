import ResidualUnitBankAdaptiveSharedGateRelaxationClosureLinearPaddingNative

/-! Infer a common private assignment from signed occurrence counts and verify
that it satisfies every incident clause through one of its private names. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows)
open OneTerminalBatch (Free)
open NeutralPart (neighbors)

set_option maxHeartbeats 650000

abbrev Query := CNF Nat × Nat
abbrev Trial := Query × Nat

def count (lits : List (Literal Nat)) (v : Nat) (b : Bool) : Nat :=
  (lits.filter (· == (v,b))).length

def favor (lits : List (Literal Nat)) (v : Nat) : Bool :=
  decide (count lits v false < count lits v true)

def majority (rows : CNF Nat) : Names :=
  let lits := rows.flatten
  rows.distinctVars.filter (favor lits)

def covers (area votes : Names) (c : Clause Nat) : Bool :=
  c.any fun l => area.contains l.1 && (votes.contains l.1 == l.2)

def certify (f : CNF Nat) (area : Names) : Bool :=
  let rows := localRows f area
  let votes := majority rows
  rows.all (covers area votes)

def pocket (p : Trial) : Names := (neighbors p.1.1 p.2).filter (· != p.1.2)

def offer (q : Query) (seed : Nat) : List Names :=
  let p := pocket (q,seed)
  if certify q.1 p then [p] else []

def atPort (q : Query) : List Names := q.1.distinctVars.flatMap (offer q)

def areas (f : CNF Nat) : List Names := f.distinctVars.flatMap (fun root => atPort (f,root))

def contract (f : CNF Nat) : CNF Nat := outsideRows f (areas f).flatten

theorem votes_exact {f : CNF Nat} {v : Nat} (live : v ∈ f.distinctVars) :
    (majority f).contains v = favor f.flatten v := by
  rw [Bool.eq_iff_iff,List.contains_iff_mem,majority,List.mem_filter]
  exact ⟨And.right,fun yes => ⟨live,yes⟩⟩

theorem certify_free {f : CNF Nat} {area : Names} (checked : certify f area = true) : Free f area := by
  intro a
  let votes := majority (localRows f area)
  let b (v : Nat) := if area.contains v then votes.contains v else a v
  refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  have every : (covers area votes c) = true := List.all_eq_true.mp checked c hc
  obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp every
  obtain ⟨inside,sign⟩ := Bool.and_eq_true_iff.mp yes
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  change (if area.contains l.1 = true then votes.contains l.1 else a l.1) = l.2
  rw [ite_eq_left inside]
  exact beq_iff_eq.mp sign

theorem area_free {f : CNF Nat} {s : Names} (used : s ∈ areas f) : Free f s := by
  obtain ⟨v,_,listed⟩ := List.mem_flatMap.mp used
  obtain ⟨w,_,seen⟩ := List.mem_flatMap.mp listed
  by_cases ok : certify f (pocket ((f,v),w)) = true
  · have same : s = pocket ((f,v),w) := by simpa [offer,ok] using seen
    exact same ▸ certify_free ok
  · simp [offer,ok] at seen

theorem certified_listed {f : CNF Nat} {root seed : Nat}
    (rootLive : root ∈ f.distinctVars) (seedLive : seed ∈ f.distinctVars)
    (check : certify f (pocket ((f,root),seed)) = true) :
    pocket ((f,root),seed) ∈ areas f := by
  refine List.mem_flatMap.mpr ⟨root,rootLive,List.mem_flatMap.mpr ⟨seed,seedLive,?_⟩⟩
  simp [offer,check]

theorem contract_exact (f : CNF Nat) (a : Nat → Bool) :
    (contract f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ (areas f).flatten,b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ => area_free) a

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,model⟩ := (contract_exact f a).mp ok
    exact ⟨b,model⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,(contract_exact f a).mpr ⟨a,fun _ _ => rfl,ok⟩⟩

theorem contract_sublist (f : CNF Nat) : (contract f).Sublist f := List.filter_sublist

def run (f : CNF Nat) : Option Bool := (RelaxationClosure.run (contract f)).orElse (fun _ => RelaxationClosure.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ hit => (RelaxationClosure.run_exact hit).trans (contract_sat f))
    (fun _ hit => RelaxationClosure.run_exact hit) found

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket
