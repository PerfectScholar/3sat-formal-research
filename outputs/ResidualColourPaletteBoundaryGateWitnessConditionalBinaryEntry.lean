import ResidualColourPaletteBoundaryGateWitnessConditionalBinary

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

abbrev Bank := List (Lit × Option Bool)

def reports (q : Input) : Bank := (alphabet q.2).map fun t => (t,answer (q,t))

def positive (bank : Bank) : Bool := bank.any fun r => r.2 == some true

def dead (bank : Bank) (t : Lit) : Bool :=
  bank.any fun r => (r.1 == t) && (r.2 == some false)

def blocked (p : Bank × CNF Nat) : Bool := p.2.any fun r => r.all (dead p.1)

def conclude (p : Bank × CNF Nat) : Option Bool :=
  if positive p.1 then some true else if blocked p then some false else none

def solveInput (q : Input) : Option Bool := conclude (reports q,q.2)

theorem reports_exact {q : Input} {t : Lit} {value : Option Bool} :
    (t,value) ∈ reports q ↔ t ∈ alphabet q.2 ∧ answer (q,t) = value := by
  constructor
  · intro found
    obtain ⟨u,live,eq⟩ := List.mem_map.mp found
    obtain rfl : u = t := congrArg Prod.fst eq
    exact ⟨live,congrArg Prod.snd eq⟩
  · rintro ⟨live,rfl⟩
    exact List.mem_map_of_mem live

theorem positive_exact {q : Input} :
    positive (reports q) = true ↔ ∃ t ∈ alphabet q.2,answer (q,t) = some true := by
  constructor
  · intro yes
    obtain ⟨⟨t,value⟩,known,eq⟩ := List.any_eq_true.mp yes
    obtain ⟨live,hit⟩ := reports_exact.mp known
    exact ⟨t,live,hit.trans (beq_iff_eq.mp eq)⟩
  · rintro ⟨t,live,yes⟩
    exact List.any_eq_true.mpr ⟨(t,some true),reports_exact.mpr ⟨live,yes⟩,rfl⟩

theorem dead_exact {q : Input} {t : Lit} :
    dead (reports q) t = true ↔ t ∈ alphabet q.2 ∧ answer (q,t) = some false := by
  constructor
  · intro yes
    obtain ⟨⟨u,value⟩,known,eq⟩ := List.any_eq_true.mp yes
    obtain ⟨name,val⟩ := Bool.and_eq_true_iff.mp eq
    obtain rfl : u = t := beq_iff_eq.mp name
    obtain ⟨live,hit⟩ := reports_exact.mp known
    exact ⟨live,hit.trans (beq_iff_eq.mp val)⟩
  · rintro ⟨live,yes⟩
    exact List.any_eq_true.mpr ⟨(t,some false),reports_exact.mpr ⟨live,yes⟩,by simp⟩

theorem blocked_unsat {b rs : CNF Nat} (thin : Binary b)
    (hit : blocked (reports ((b,build b),rs),rs) = true) : ¬ (b ++ rs).Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨base,full⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
  obtain ⟨row,used,all⟩ := List.any_eq_true.mp hit
  obtain ⟨t,member,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ used)
  have gone := List.all_eq_true.mp all _ member
  exact answer_false thin (dead_exact.mp gone).2 a base full on

theorem solveInput_exact {b rs : CNF Nat} {result : Bool} (thin : Binary b)
    (hit : solveInput ((b,build b),rs) = some result) : result = true ↔ (b ++ rs).Satisfiable := by
  simp only [solveInput,conclude] at hit
  split at hit
  · rename_i yes
    have eq : true = result := Option.some.inj hit
    obtain ⟨_,_,found⟩ := positive_exact.mp yes
    obtain ⟨a,base,full,_⟩ := answer_true thin found
    rw [← eq]
    exact iff_of_true rfl ⟨a,by simp [CNF.eval_append,base,full]⟩
  · split at hit
    · rename_i no
      have eq : false = result := Option.some.inj hit
      rw [← eq]
      exact iff_of_false (by decide) (blocked_unsat thin no)
    · contradiction

theorem solveInput_available_of_cover {q : Input} {row : Clause Nat} (member : row ∈ q.2)
    (covered : ∀ t ∈ row,(answer (q,t)).isSome = true) : (solveInput q).isSome = true := by
  by_cases yes : positive (reports q) = true
  · simp [solveInput,conclude,yes]
  · have blockedRow : row.all (dead (reports q)) = true := by
      apply List.all_eq_true.mpr
      intro t here
      have coveredT := covered _ here
      have live := alphabet_exact.mpr (List.mem_flatten.mpr ⟨row,member,here⟩)
      obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp coveredT
      cases v
      · exact dead_exact.mpr ⟨live,found⟩
      · exact (yes (positive_exact.mpr ⟨t,live,found⟩)).elim
    have no : blocked (reports q,q.2) = true := List.any_eq_true.mpr ⟨row,member,blockedRow⟩
    simp [solveInput,conclude,yes,no]

def fromFrame (p : Latent.Frame) : Option Bool :=
  let b := p.1.1
  let g := (b,p.2)
  solveInput (g,Pinned.execute (g,p.1.2.map demand))

def fromScope (s : Scope) : Option Bool := fromFrame (Exchange.attach (Latent.openFrame s))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else fromScope (Roots.preparedScope q)

def direct (f : CNF Nat) : Option Bool :=
  let b := thinPart f
  solveInput ((b,build b),f)

def run (f : CNF Nat) : Option Bool :=
  (Pinned.run f).orElse fun _ => (attempt (WitnessSplit.prepare f)).orElse fun _ => direct f

theorem fromScope_exact {s : Scope} {a : Bool} (hit : fromScope s = some a) :
    a = true ↔ (Semantic.fold s).Satisfiable :=
  (solveInput_exact (compiled_binary _) hit).trans ((Pinned.execute_exact (compiled_binary _)).trans
    ((all_demands_exact s).trans (Semantic.fold_exact s).symm))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  apply Iff.trans _ (Semantic.foldCNF_exact f)
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · have result : false = b := by simpa [attempt,closed] using hit
    have folded : Semantic.foldCNF f = [[]] := by simp [Semantic.foldCNF,Semantic.foldPrepared,closed]
    rw [← result,folded]
    exact iff_of_false (by decide) (by rintro ⟨a,ha⟩; simp [CNF.eval_cons] at ha)
  · have result : fromScope (Roots.preparedScope (WitnessSplit.prepare f)) = some b := by
      simpa [attempt,closed] using hit
    simpa [Semantic.foldCNF,Semantic.foldPrepared,closed] using fromScope_exact result

theorem direct_exact {f : CNF Nat} {a : Bool} (hit : direct f = some a) :
    a = true ↔ f.Satisfiable := by
  refine (solveInput_exact (thinPart_binary f) hit).trans ⟨?_,?_⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)).2⟩
  · rintro ⟨a,model⟩
    exact ⟨a,by simp [CNF.eval_append,thinPart_eval model,model]⟩

theorem run_exact {f : CNF Nat} {ans : Bool} (hit : run f = some ans) :
    ans = true ↔ f.Satisfiable :=
  orElse_sound (fun _ seen => Pinned.run_exact seen)
    (fun _ seen => orElse_sound (fun _ a => attempt_exact a) (fun _ a => direct_exact a) seen) hit

theorem preserves_previous_answer {f : CNF Nat} {a : Bool} (hit : Pinned.run f = some a) :
    run f = some a := by
  simp [run,hit]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary
