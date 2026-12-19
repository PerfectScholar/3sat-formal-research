import ResidualFanoRectangleAutoNative
import ResidualBinaryTorsoArticulationNative
import ResidualPhaseHullSplitNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Compose

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.HullSplit (meet binary_iff)
open SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (Piece pieces pieces_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either either_true either_false)

set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

abbrev Cut := BinaryTorsoPath.Articulation.Query
abbrev PortData := Nat × CNF Nat × List (CNF Nat)

open BinaryTorsoPath

def localSolve (f : CNF Nat) : Option Bool :=
  if ProjectionWidth.HullSplit.binary f then some (TwoSAT.solve f) else Auto.run f

def independent (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else meet ((pieces f).map fun p => localSolve p.2)

def preparePort (q : Cut) : PortData := (q.2,Articulation.guard q,Articulation.arms q)

def branch (p : PortData) (b : Bool) : Option Bool :=
  if p.2.1.eval (fun _ => b) then
    meet (p.2.2.map fun f => localSolve (Articulation.withValue (f,p.1) b))
  else some false

def port (q : Cut) : Option Bool :=
  let p := preparePort q
  either [branch p false,branch p true]

def selected (f : CNF Nat) : Option Nat :=
  f.distinctVars.find? (fun x => (port (f,x)).isSome)

def scan (f : CNF Nat) : Option Bool := (selected f).elim none (fun x => port (f,x))

def run (f : CNF Nat) : Option Bool :=
  (independent f).orElse (fun _ => (Auto.run f).orElse (fun _ => scan f))

theorem local_exact {f : CNF Nat} {b : Bool} (hit : localSolve f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold localSolve at hit
  split at hit
  · rename_i passes
    rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,
      and_iff_right ((binary_iff _).mp passes)]
  · exact Auto.run_exact hit

theorem local_preserves {f : CNF Nat} {b : Bool} (hit : Auto.run f = some b) :
    localSolve f = some b := by
  cases ans : localSolve f with
  | none =>
    unfold localSolve at ans
    split at ans
    · contradiction
    · rw [hit] at ans
      contradiction
  | some c =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((local_exact ans).trans (Auto.run_exact hit).symm))

private theorem combine_exact {A : Type} {xs : List A} {test : A → Option Bool} {P : A → Prop}
    (pointwise : ∀ x ∈ xs, ∀ {b},test x = some b → (b = true ↔ P x)) {result : Bool}
    (out : meet (xs.map test) = some result) : result = true ↔ ∀ x ∈ xs,P x := by
  unfold meet at out
  split at out
  · rename_i bad
    obtain rfl := Option.some.inj out
    obtain ⟨x,hx,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp bad)
    exact ⟨fun contra => (Bool.false_ne_true contra).elim,
      fun all => (pointwise x hx no).mpr (all x hx)⟩
  · split at out
    · rename_i all
      obtain rfl := Option.some.inj out
      refine ⟨fun _ x hx => ?_,fun _ => rfl⟩
      exact (pointwise x hx (beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hx)))).mp rfl
    · contradiction

private theorem combine_defined {A : Type} {xs : List A} {test : A → Option Bool}
    (answers : ∀ x ∈ xs,(test x).isSome = true) : (meet (xs.map test)).isSome = true := by
  unfold meet
  split
  · rfl
  · rename_i no
    have all : (xs.map test).all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      have complete := answers x hx
      cases ans : test x with
      | none => simp [ans] at complete
      | some b =>
        cases b
        · exact (no (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,ans⟩))).elim
        · rfl
    rw [ite_eq_left all]
    rfl

theorem independent_exact {f : CNF Nat} {b : Bool} (hit : independent f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold independent at hit
  split at hit
  · rename_i empty
    obtain rfl := Option.some.inj hit
    refine ⟨fun impossible => (Bool.false_ne_true impossible).elim,?_⟩
    rintro ⟨a,model⟩
    exact (CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp empty)
  · rename_i absent
    have noEmpty : [] ∉ f := fun h => absent (List.contains_iff_mem.mpr h)
    exact (combine_exact (fun (p : Piece) _ _ h => local_exact h) hit).trans (pieces_exact noEmpty).symm

theorem independent_defined {f : CNF Nat}
    (decisions : ∀ p ∈ pieces f,(localSolve p.2).isSome = true) : (independent f).isSome = true := by
  unfold independent
  split
  · rfl
  · exact combine_defined decisions

theorem branch_exact {q : Cut} {b result : Bool}
    (hit : branch (preparePort q) b = some result) : result = true ↔ Articulation.admits q b := by
  rw [Articulation.admits_iff_arms q b]
  change (if (Articulation.guard q).eval (fun _ => b) then meet ((Articulation.arms q).map
    (fun f => localSolve (Articulation.withValue (f,q.2) b))) else some false) = some result at hit
  split at hit
  · rename_i allowed
    have armSound (f : CNF Nat) (_ : f ∈ Articulation.arms q) {c : Bool}
        (seen : localSolve (Articulation.withValue (f,q.2) b) = some c) : c = true ↔ Articulation.admits (f,q.2) b :=
      (local_exact seen).trans (Articulation.withValue_exact (f,q.2) b)
    exact (combine_exact armSound hit).trans (and_iff_right allowed).symm
  · rename_i forbidden
    obtain rfl := Option.some.inj hit
    exact ⟨fun nope => (Bool.false_ne_true nope).elim,fun both => (forbidden both.1).elim⟩

theorem port_exact {q : Cut} {b : Bool} (hit : port q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases b
  · refine ⟨fun impossible => (Bool.false_ne_true impossible).elim,?_⟩
    rintro ⟨a,model⟩
    have refuted := (either_false _).mp hit
    cases h : a q.2
    · have no : branch (preparePort q) false = some false :=
        refuted _ (by simp)
      exact (branch_exact no).mpr ⟨a,model,h⟩
    · have no : branch (preparePort q) true = some false :=
        refuted _ (by simp)
      exact (branch_exact no).mpr ⟨a,model,h⟩
  · refine ⟨fun _ => ?_,fun _ => rfl⟩
    have used := (either_true _).mp hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with h | h
    · obtain ⟨a,m,_⟩ := (branch_exact h.symm).mp rfl
      exact ⟨a,m⟩
    · obtain ⟨a,m,_⟩ := (branch_exact h.symm).mp rfl
      exact ⟨a,m⟩

theorem port_defined {q : Cut}
    (answers : ∀ f ∈ Articulation.arms q, ∀ b,(localSolve (Articulation.withValue (f,q.2) b)).isSome = true) :
    (port q).isSome = true := by
  have each (b : Bool) : (branch (preparePort q) b).isSome = true := by
    change (if (Articulation.guard q).eval (fun _ => b) then meet ((Articulation.arms q).map
      (fun f => localSolve (Articulation.withValue (f,q.2) b))) else some false).isSome = true
    split
    · exact combine_defined (fun f hf => answers f hf b)
    · rfl
  have lo := each false
  have hi := each true
  cases left : branch (preparePort q) false with
  | none => simp [left] at lo
  | some x =>
    cases right : branch (preparePort q) true with
    | none => simp [right] at hi
    | some y => cases x <;> cases y <;> simp [port,either,left,right]

theorem scan_exact {f : CNF Nat} {b : Bool} (hit : scan f = some b) :
    b = true ↔ f.Satisfiable := by
  cases picked : selected f with
  | none => simp [scan,picked] at hit
  | some x => exact port_exact (q := (f,x)) (by simpa only [scan,picked,Option.elim_some] using hit)

theorem scan_defined {f : CNF Nat} {x : Nat} (live : x ∈ f.distinctVars)
    (enough : (port (f,x)).isSome = true) : (scan f).isSome = true := by
  cases picked : selected f with
  | none => exact ((List.find?_eq_none.mp picked x live) enough).elim
  | some y =>
    have passes : (port (f,y)).isSome = true :=
      List.find?_some (p := fun z => (port (f,z)).isSome) picked
    simpa only [scan,picked,Option.elim_some] using passes

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) :
    b = true ↔ f.Satisfiable := by
  cases part : independent f with
  | none =>
    cases prior : Auto.run f with
    | none => exact scan_exact (by simpa only [run,part,prior,Option.orElse_none] using hit)
    | some value => exact Auto.run_exact (prior.trans (by simpa only [run,part,prior,Option.orElse_none,
        Option.orElse_some] using hit))
  | some value => exact independent_exact (part.trans (by simpa only [run,part,Option.orElse_some] using hit))

theorem run_defined {f : CNF Nat} (defined :
    (independent f).isSome = true ∨ (Auto.run f).isSome = true ∨ (scan f).isSome = true) :
    (run f).isSome = true := by
  cases part : independent f <;> cases prior : Auto.run f <;> simp_all [run]

theorem run_for_components {f : CNF Nat} (decisions : ∀ p ∈ pieces f,(localSolve p.2).isSome = true) :
    ∃ b,run f = some b ∧ (b = true ↔ f.Satisfiable) := by
  have got := run_defined (Or.inl (independent_defined decisions))
  cases ans : run f with
  | none => simp [ans] at got
  | some b => exact ⟨b,rfl,run_exact ans⟩

theorem run_for_port {f : CNF Nat} {v : Nat} (live : v ∈ f.distinctVars)
    (decisions : ∀ g ∈ Articulation.arms (f,v),∀ b,(localSolve (Articulation.withValue (g,v) b)).isSome = true) :
    ∃ b,run f = some b ∧ (b = true ↔ f.Satisfiable) := by
  have got := run_defined (Or.inr (Or.inr (scan_defined live (port_defined decisions))))
  cases ans : run f with
  | none => simp [ans] at got
  | some b => exact ⟨b,rfl,run_exact ans⟩

theorem run_preserves_port {f : CNF Nat} {v : Nat} {b : Bool} (live : v ∈ f.distinctVars)
    (hit : port (f,v) = some b) : run f = some b := by
  have good : (port (f,v)).isSome = true := by rw [hit]; rfl
  have got := run_defined (Or.inr (Or.inr (scan_defined live good)))
  cases ans : run f with
  | none => simp [ans] at got
  | some c => exact congrArg some (Bool.eq_iff_iff.mpr ((run_exact ans).trans (port_exact hit).symm))

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Compose
