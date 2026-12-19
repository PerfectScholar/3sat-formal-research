import ResidualSeedDomainImplicationCover

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open TwoTerminal (Names outsideRows)
open BranchAgreement (Lit)

def seededFormula (ctx : SeedBoundary.Context) (code : CNF Nat) (p : Lit) : CNF Nat :=
  condition code (BranchAgreement.close ctx p)

def pickScope (f : CNF Nat) (p : Lit) (binary : CNF Nat) : Option Names :=
  let chosen := TwoSAT.chosenLiterals binary
  let d := decode f (fun v => chosen.contains (v,true))
  if d.contains p.1 && passes f d then some d else none

def pickFrom (f : CNF Nat) (p : Lit) (proposal : Option (CNF Nat)) : Option Names :=
  proposal.bind (pickScope f p)

def trySeed (ctx : SeedBoundary.Context) (code : CNF Nat) (p : Lit) : Option Names :=
  let f := seededFormula ctx code p
  if unitClash f then none else
    (pickFrom ctx.1.1 p (cheapPlan f)).orElse fun _ => pickFrom ctx.1.1 p (plan f)

def first (f : CNF Nat) : Option Names :=
  let ctx := SeedBoundary.setup f
  let code := compile f
  ctx.1.2.findSome? (trySeed ctx code)

def erasedNames (f : CNF Nat) : Names := (first f).getD []
def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

private theorem picked_scope_valid {f : CNF Nat} {p : Lit} {plan : Option (CNF Nat)} {d : Names}
    (hit : pickFrom f p plan = some d) : p.1 ∈ d ∧ d ⊆ f.distinctVars ∧ passes f d = true := by
  cases plan with
  | none => cases hit
  | some b =>
    let s := decode f (TwoSAT.assignment b)
    have check : (if s.contains p.1 && passes f s then some s else none) = some d := hit
    by_cases ready : (s.contains p.1 && passes f s) = true
    · rw [ite_eq_left ready] at check
      have eq : s = d := Option.some.inj check
      obtain ⟨head,valid⟩ := Bool.and_eq_true_iff.mp ready
      exact eq ▸ ⟨List.contains_iff_mem.mp head,List.filter_sublist.subset,valid⟩
    · rw [ite_eq_right ready] at check
      cases check

theorem tried_scope_valid {ctx : SeedBoundary.Context} {code : CNF Nat} {p : Lit} {d : Names}
    (hit : trySeed ctx code p = some d) : p.1 ∈ d ∧ d ⊆ ctx.1.1.distinctVars ∧ passes ctx.1.1 d = true := by
  let src := seededFormula ctx code p
  change (if unitClash src then none else
    (pickFrom ctx.1.1 p (cheapPlan src)).orElse fun _ => pickFrom ctx.1.1 p (plan src)) = _ at hit
  split at hit
  · cases hit
  cases h : pickFrom ctx.1.1 p (cheapPlan src) with
  | none =>
    rw [h] at hit
    exact picked_scope_valid hit
  | some d' =>
    rw [h] at hit
    exact (Option.some.inj hit) ▸ picked_scope_valid h

private theorem picks_conditioned_model {f b : CNF Nat} {p : Lit}
    (small : ∀ r ∈ f, r.length ≤ 3) (live : p.1 ∈ f.distinctVars)
    (model : (seededFormula (SeedBoundary.setup f) (compile f) p).eval (TwoSAT.assignment b) = true) :
    pickFrom f p (some b) = some (decode f (TwoSAT.assignment b)) := by
  let ctx := SeedBoundary.setup f
  let facts := BranchAgreement.close ctx p
  let a := TwoSAT.assignment b
  have exactModel : (condition (compile f) facts).eval a = true := model
  have decoded := (GuardAnchorChain.condition_exact _ _ _).mp exactModel
  have initial : BranchAgreement.mark p ∈ BranchAgreement.initial ctx p :=
    List.mem_filter.mpr ⟨BranchAgreement.mem_roster.mpr live,by simp⟩
  have hasMark : BranchAgreement.mark p ∈ facts := BranchAgreement.initial_sub_close ctx p initial
  have pinned : present p.1 true ∈ facts.flatMap pinsOf :=
    List.mem_flatMap.mpr ⟨BranchAgreement.mark p,hasMark,List.mem_cons_self⟩
  have root : p.1 ∈ decode f a := decode_mem.mpr ⟨live,beq_iff_eq.mp (decoded.1 _ pinned)⟩
  have check : passes f (decode f a) = true := passes_iff.mpr (compile_decodes small decoded.2)
  change (if (decode f a).contains p.1 && passes f (decode f a) then some (decode f a) else none) = _
  rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr root,check⟩)]

theorem seed_recovers_of_plan {f b : CNF Nat} {p : Lit}
    (small : ∀ r ∈ f, r.length ≤ 3) (live : p.1 ∈ f.distinctVars)
    (hit : plan (seededFormula (SeedBoundary.setup f) (compile f) p) = some b) :
    ∃ d, trySeed (SeedBoundary.setup f) (compile f) p = some d := by
  let src := seededFormula (SeedBoundary.setup f) (compile f) p
  have eval : b.eval (TwoSAT.assignment b) = true :=
    TwoSAT.eval_assignment_of_satisfiable (plan_binary hit) (plan_sat hit)
  have model := plan_lifts hit _ eval
  have no : unitClash src = false := Bool.eq_false_of_not_eq_true fun bad => unitClash_unsat bad ⟨_,model⟩
  have accepted := picks_conditioned_model small live model
  change plan src = some b at hit
  have unfoldSeed : trySeed (SeedBoundary.setup f) (compile f) p =
      ((pickFrom f p (cheapPlan src)).orElse fun _ => pickFrom f p (plan src)) := by
    change (if unitClash src then none else _) = _
    rw [ite_eq_right (by simp [no])]
    rfl
  rw [unfoldSeed]
  cases h : pickFrom f p (cheapPlan src) with
  | none =>
    refine ⟨decode f (TwoSAT.assignment b),?_⟩
    change pickFrom f p (plan src) = _
    rw [hit]
    exact accepted
  | some d =>
    exact ⟨d,rfl⟩

theorem seed_recovers_of_cheapPlan {f b : CNF Nat} {p : Lit}
    (small : ∀ r ∈ f, r.length ≤ 3) (live : p.1 ∈ f.distinctVars)
    (hit : cheapPlan (seededFormula (SeedBoundary.setup f) (compile f) p) = some b) (sat : b.Satisfiable) :
    trySeed (SeedBoundary.setup f) (compile f) p = some (decode f (TwoSAT.assignment b)) := by
  let src := seededFormula (SeedBoundary.setup f) (compile f) p
  have model := cheap_lifts hit _ (TwoSAT.eval_assignment_of_satisfiable (cheap_binary hit) sat)
  have h := picks_conditioned_model small live model
  have no : unitClash src = false := Bool.eq_false_of_not_eq_true fun bad => unitClash_unsat bad ⟨_,model⟩
  change (if unitClash src then none else
    (pickFrom f p (cheapPlan src)).orElse fun _ => pickFrom f p (plan src)) = _
  rw [ite_eq_right (by simp [no]),show cheapPlan src = some b from hit,h]
  rfl

theorem first_scope_valid {f : CNF Nat} {d : Names} (hit : first f = some d) :
    d ≠ [] ∧ d ⊆ f.distinctVars ∧ passes f d = true := by
  obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨root,live,valid⟩ := tried_scope_valid found
  exact ⟨fun empty => List.not_mem_nil (empty ▸ root),live,valid⟩

theorem shortened_of_first {f : CNF Nat} {d : Names} (hit : first f = some d) :
    (erase f).length < f.length := by
  have ⟨nonempty,live,_⟩ := first_scope_valid hit
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (live hv))
  have inCut : v ∈ erasedNames f := by simpa [erasedNames,hit] using hv
  have paid : TwoTerminal.touches (erasedNames f) r = true :=
    (TwoTerminal.touches_iff ..).mpr ⟨(v,bit),hl,inCut⟩
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simp [paid]⟩

theorem shortened_of_seed {f : CNF Nat} {p : Lit} {d : Names} (live : p.1 ∈ f.distinctVars)
    (hit : trySeed (SeedBoundary.setup f) (compile f) p = some d) :
    (erase f).length < f.length := by
  cases h : first f with
  | some d => exact shortened_of_first h
  | none =>
    have indexed : p ∈ (SeedBoundary.setup f).1.2 :=
      (GuardImplicationTable.vertices_mem f p).mpr (CNF.mem_distinctVars.mp live)
    have miss := List.findSome?_eq_none_iff.mp h p indexed
    rw [hit] at miss
    contradiction

theorem shortened_of_plan {f b : CNF Nat} {p : Lit}
    (small : ∀ r ∈ f, r.length ≤ 3) (live : p.1 ∈ f.distinctVars)
    (hit : plan (seededFormula (SeedBoundary.setup f) (compile f) p) = some b) :
    (erase f).length < f.length := by
  obtain ⟨_,region⟩ := seed_recovers_of_plan small live hit
  exact shortened_of_seed live region

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true := by
  let scopes := (first f).toList
  have names : scopes.flatten = erasedNames f := by cases h : first f <;> simp [scopes,erasedNames,h]
  rw [erase,← names]
  apply OneTerminalBatch.batch_exact
  intro d hd
  cases h : first f with
  | none => simp [scopes,h] at hd
  | some z =>
    have eq : d = z := by simpa [scopes,h] using hd
    subst d
    exact internal_free (passes_iff.mp (first_scope_valid h).2.2).2

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

def retry (f : CNF Nat) : Option Bool :=
  (BranchAgreement.attempt (erase f)).elim (BinaryDomain.attempt f) some

def attempt (f : CNF Nat) : Option Bool :=
  (BranchAgreement.attempt f).elim (retry f) some

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : BranchAgreement.attempt f with
  | some _ => exact BranchAgreement.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    cases fast : BranchAgreement.attempt (erase f) with
    | none => exact BinaryDomain.attempt_sound (by simpa [attempt,old,retry,fast] using hit)
    | some c =>
      have same : c = b := by simpa [attempt,old,retry,fast] using hit
      subst b
      exact (BranchAgreement.attempt_sound fast).trans (erase_sat f)

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : BinaryDomain.attempt f = some b) :
    attempt f = some b := by
  cases result : attempt f with
  | none =>
    have old : BranchAgreement.attempt f = none := by
      cases h : BranchAgreement.attempt f with
      | none => rfl
      | some _ => simp [attempt,h] at result
    cases fast : BranchAgreement.attempt (erase f) <;> simp [attempt,old,retry,fast,hit] at result
  | some c =>
    have equal : (c = true) ↔ (b = true) := (attempt_sound result).trans (BinaryDomain.attempt_sound hit).symm
    have same : c = b := Bool.eq_iff_iff.mpr equal
    exact congrArg some same

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
