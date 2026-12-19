import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredPhaseNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedReuseNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names Ends Region checkLayout outsideRows specification bits forbidden)

set_option maxHeartbeats 1000000

abbrev Input := CNF Nat × Region
abbrev Entry := (Bool × Bool) × Option Bool
abbrev Table := List Entry
abbrev Offer := Region × CNF Nat

def phase (z : Input) (p : Bool × Bool) : Option Bool :=
  evalPhase (specification z.1 z.2.1 z.2.2 p.1 p.2)

def table (z : Input) : Table := bits.map fun p => (p,phase z p)

def encodeTable (ends : Ends) (rows : Table) : CNF Nat :=
  (rows.filter fun record => record.2 == some false).map fun record => forbidden ends record.1

def summarize (z : Input) : Option (CNF Nat) :=
  let rows := table z
  if rows.all (fun record => record.2.isSome) then some (encodeTable z.2.1 rows) else none

private theorem encodeTable_eq (z : Input) :
    encodeTable z.2.1 (table z) =
      TwoTerminal.summarizeWith (fun f => evalPhase f == some false) z.1 z.2.1 z.2.2 := by
  simp only [encodeTable,table,List.filter_map,List.map_map,phase,TwoTerminal.summarizeWith]
  rfl

theorem summarize_rows {z : Input} {g : CNF Nat} (out : summarize z = some g) :
    ∀ r ∈ g,∃ p : Bool × Bool,r = forbidden z.2.1 p := by
  dsimp only [summarize] at out
  split at out
  · obtain rfl := Option.some.inj out
    intro r hr
    obtain ⟨record,_,same⟩ := List.mem_map.mp hr
    exact ⟨record.1,same.symm⟩
  · contradiction

theorem summarize_exact {z : Input} {g : CNF Nat} (out : summarize z = some g)
    (a : Nat → Bool) :
    g.eval a = true ↔ (specification z.1 z.2.1 z.2.2 (a z.2.1.1) (a z.2.1.2)).Satisfiable := by
  dsimp only [summarize] at out
  split at out
  · rename_i full
    obtain rfl := Option.some.inj out
    let f := specification z.1 z.2.1 z.2.2 (a z.2.1.1) (a z.2.1.2)
    let p := (a z.2.1.1,a z.2.1.2)
    have used : (p,phase z p) ∈ table z := List.mem_map_of_mem (TwoTerminal.bits_complete ..)
    obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp full _ used)
    have yes : evalPhase f = some b := answer
    rw [encodeTable_eq,TwoTerminal.summarizeWith_eval]
    change (evalPhase f == some false) = false ↔ f.Satisfiable
    rw [yes,← eval_sound yes]
    cases b <;> decide
  · contradiction

theorem summarize_of_complete (z : Input) (all : ∀ p ∈ bits,(phase z p).isSome = true) :
    summarize z = some (encodeTable z.2.1 (table z)) := by
  have good : (table z).all (fun record => record.2.isSome) = true := by
    simp only [table,List.all_eq_true,List.forall_mem_map]
    exact all
  simp only [summarize,good,ite_true]

theorem summarize_length {z : Input} {g : CNF Nat} (out : summarize z = some g) : g.length ≤ 4 := by
  dsimp only [summarize] at out
  split at out
  · obtain rfl := Option.some.inj out
    simpa only [encodeTable,List.length_map,table,show bits.length = 4 from rfl] using
      (List.length_filter_le (fun record : Entry => record.2 == some false) (table z))
  · contradiction

def offer (f : CNF Nat) (q : Region) : Option Offer :=
  if checkLayout true f q then (summarize (f,q)).map (fun g => (q,g)) else none

def select (f : CNF Nat) : Option Offer :=
  (TwoTerminal.candidates f.distinctVars.length f).findSome? (offer f)

theorem offer_spec {f : CNF Nat} {q : Region} {next : Offer} (out : offer f q = some next) :
    next.1 = q ∧ TwoTerminal.Allowed f q.2.length q.1 q.2 ∧ summarize (f,q) = some next.2 := by
  unfold offer at out
  split at out
  · rename_i h
    cases e : summarize (f,q) with
    | none => simp [e] at out
    | some g =>
      have eq : (q,g) = next := by simpa [e] using out
      subst next
      exact ⟨rfl,(TwoTerminal.checkLayout_iff f q).mp h,rfl⟩
  · contradiction

theorem selected_spec {f : CNF Nat} {d : Offer} (out : select f = some d) :
    TwoTerminal.Allowed f d.1.2.length d.1.1 d.1.2 ∧ d.1.1.1 ∈ f.distinctVars ∧ d.1.1.2 ∈ f.distinctVars ∧
      summarize (f,d.1) = some d.2 := by
  obtain ⟨front,q,tail,equals,run,_⟩ := List.findSome?_eq_some_iff.mp out
  have listed : q ∈ TwoTerminal.candidates f.distinctVars.length f := by
    rw [equals]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨r,seed,rfl⟩ := List.mem_map.mp listed
  obtain ⟨same,ok,response⟩ := offer_spec run
  have names := (TwoTerminal.mem_seeds.mp seed)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [same] using ok
  · rw [same]
    exact names.1
  · rw [same]
    exact names.2.1
  · rwa [same]

theorem select_exists {f : CNF Nat} {q : Region} {g : CNF Nat}
    (seen : q ∈ TwoTerminal.candidates f.distinctVars.length f)
    (layout : checkLayout true f q = true) (finite : summarize (f,q) = some g) :
    (select f).isSome = true := by
  cases h : select f with
  | some => rfl
  | none =>
    have miss := List.findSome?_eq_none_iff.mp h q seen
    simp [offer,layout,finite] at miss

def replace (f : CNF Nat) (d : Offer) : CNF Nat := outsideRows f d.1.2 ++ d.2

theorem replace_exact {f : CNF Nat} {d : Offer}
    (layout : TwoTerminal.Allowed f d.1.2.length d.1.1 d.1.2)
    (found : summarize (f,d.1) = some d.2) (a : Nat → Bool) :
    (replace f d).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ d.1.2,b v = a v) ∧ f.eval b = true :=
  TwoTerminal.combine_exact a ((summarize_exact found a).trans
    (TwoTerminal.specification_extends layout.1 layout.2.1 layout.2.2.1 layout.2.2.2.2.2.2 a))

theorem replace_sat {f : CNF Nat} {d : Offer} (out : select f = some d) :
    (replace f d).Satisfiable ↔ f.Satisfiable := by
  have facts := selected_spec out
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,yes⟩ := (replace_exact facts.1 facts.2.2.2 a).mp ok
    exact ⟨b,yes⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,(replace_exact facts.1 facts.2.2.2 a).mpr ⟨a,fun _ _ => rfl,ok⟩⟩

theorem replacement_vars {f : CNF Nat} {d : Offer} (out : select f = some d) {v : Nat}
    (used : v ∈ (replace f d).distinctVars) : v ∈ f.distinctVars ∧ v ∉ d.1.2 := by
  have facts := selected_spec out
  obtain ⟨r,hr,b,inside⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with left | right
  · exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_outside.mp left).1,b,inside⟩),
      (TwoTerminal.mem_outside.mp left).2 (v,b) inside⟩
  · obtain ⟨p,rfl⟩ := summarize_rows facts.2.2.2 r right
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at inside
    rcases inside with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨facts.2.1,facts.1.2.1⟩
    · exact ⟨facts.2.2.1,facts.1.2.2.1⟩

theorem descends {f : CNF Nat} {d : Offer} (out : select f = some d) :
    (replace f d).numVars < f.numVars := by
  have layout := (selected_spec out).1
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ layout.2.2.2.1
  have includes : (replace f d).distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
    fun _ seen => List.mem_toFinset.mpr (replacement_vars out (List.mem_toFinset.mp seen)).1
  have miss : i ∉ (replace f d).distinctVars.toFinset :=
    fun seen => (replacement_vars out (List.mem_toFinset.mp seen)).2 hi
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨includes,fun eq => miss (eq.symm ▸ List.mem_toFinset.mpr (layout.2.2.2.2.1 hi))⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict

def step (f : CNF Nat) : CNF Nat := (select f).elim f (replace f)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : select f with
  | none => simp [step,h]
  | some d => simpa only [step,h,Option.elim_some] using replace_sat h

theorem step_names (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  cases h : select f with
  | none => simpa [step,h] using hv
  | some d => exact (replacement_vars h (by simpa only [step,h,Option.elim_some] using hv)).1

def run (f : CNF Nat) : CNF Nat := step^[f.numVars] f

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  have each (n : Nat) (g : CNF Nat) : (step^[n] g).Satisfiable ↔ g.Satisfiable := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (step g)).trans (step_sat g)
  exact each _ _

theorem run_stable (f : CNF Nat) : select (run f) = none := by
  have bound (n : Nat) (g : CNF Nat) (fuel : g.numVars ≤ n) : select (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : select g with
      | none => exact h
      | some d =>
        have less := descends h
        omega
    | succ n ih =>
      cases h : select g with
      | none =>
        have fixed : step g = g := by simp [step,h]
        rwa [Function.iterate_fixed fixed]
      | some d =>
        rw [Function.iterate_succ_apply]
        apply ih
        have less := descends h
        simp only [step,h,Option.elim_some]
        omega
  exact bound _ _ le_rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions
