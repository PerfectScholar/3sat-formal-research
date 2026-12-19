import ResidualCyclicWindowAffineDirectedCapacityBranchNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 17500
set_option maxHeartbeats 3600000

def base (s : State) (l : Literal Nat) : State := (s.1,source s.2 l)

def search (s : State) (r : Clause Nat) : Bool := decideDenied s r == some false

def learnFrom (s : State) (bank : CNF Nat) : CNF Nat := bank.filter (search s)

def learned (s : State) (l : Literal Nat) : CNF Nat := learnFrom (base s l) (threats s l)

def frame (s : State) (l : Literal Nat) : CNF Nat :=
  let q := base s l
  q.2 ++ learnFrom q (threats s l)

theorem search_sound {s : State} {r : Clause Nat} {a : Nat → Bool}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (hit : search s r = true)
    (board : s.1.Holds a) (ordinary : s.2.eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  exact Bool.false_ne_true ((decide_denied_exact thin (beq_iff_eq.mp hit)).mpr ⟨a,board,ordinary,off⟩)

theorem frame_contains {s : State} {l : Literal Nat} {a : Nat → Bool}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (board : s.1.Holds a) (ordinary : (source s.2 l).eval a = true) :
    (frame s l).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with prev | new
  · exact (CNF.eval_eq_true_iff ..).mp ordinary r prev
  · exact search_sound (source_width thin l) (List.mem_filter.mp new).2 board ordinary

theorem frame_width {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    ∀ r ∈ frame s l,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with prev | new
  · exact source_width thin l r prev
  · exact threats_width (List.mem_filter.mp new).1

theorem frame_source {s : State} {l : Literal Nat} {a : Nat → Bool} (h : (frame s l).eval a = true) :
    (source s.2 l).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp h r (List.mem_append_left _ used)

theorem certified_removed {s : State} {l : Literal Nat} {r : Clause Nat}
    (used : r ∈ threats s l) (hit : search (base s l) r = true)
    {a : Nat → Bool} (h : (frame s l).eval a = true) : r.eval a = true :=
  (CNF.eval_eq_true_iff ..).mp h r
    (List.mem_append_right _ (List.mem_filter.mpr ⟨used,hit⟩))

def compile (s : State) (l : Literal Nat) : State := compileAgainst s l (frame s l)

theorem compile_exact {s : State} {l : Literal Nat} (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (compile s l) ↔ OnFrame s l (frame s l) :=
  compile_against_exact width (frame_width width l) (fun _ => frame_source)

theorem on_joint {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    OnFrame s l (frame s l) → SourceEnvelope.OnJoint s l := by
  rintro ⟨d,flip,kernel,rule⟩
  exact ⟨d,flip,kernel,fun a board body => rule a (frame_contains thin board body)⟩

def Complete (s : State) (l : Literal Nat) : Prop :=
  ∀ c ∈ threats s l, (¬ ∃ a,s.1.Holds a ∧ (source s.2 l).eval a = true ∧ c.eval a = false) →
    search (base s l) c = true

theorem joint_exact_of_complete {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (adequate : Complete s l) : Satisfiable (compile s l) ↔ SourceEnvelope.OnJoint s l := by
  refine (compile_exact thin).trans ⟨on_joint thin,of_local_lifts thin (fun _ => frame_source) ?_⟩
  intro c inBank a model off
  by_contra impossible
  exact Bool.false_ne_true (off.symm.trans (certified_removed inBank (adequate c inBank impossible) model))

def mask (s : State) (l : Literal Nat) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then ShortRepair.decideState (compile s l) else none

theorem mask_exact {s : State} {l : Literal Nat} {b : Bool} (hit : mask s l = some b) :
    b = true ↔ OnFrame s l (frame s l) := by
  by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
  · have width : ∀ r ∈ s.2,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)
    have decided : ShortRepair.decideState (compile s l) = some b := by simpa [mask,thin] using hit
    exact (ShortRepair.decideState_exact decided).trans (compile_exact width)
  · simp [mask,thin] at hit

theorem mask_certifies {s : State} {l : Literal Nat} (hit : mask s l = some true) :
    SourceEnvelope.OnJoint s l := by
  have gate : s.2.all AffineBinaryAbsorption.binary = true := by
    by_contra no
    simp [mask,no] at hit
  exact on_joint (fun r hr => of_decide_eq_true (List.all_eq_true.mp gate r hr)) ((mask_exact hit).mp rfl)

#print axioms frame_contains
#print axioms joint_exact_of_complete
#print axioms mask_certifies

open Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Out := encOption B
private abbrev Inputs := encPair S L

private theorem source_poly : ComputableInPolyTime (fun p : State × Literal Nat => source p.1.2 p.2) Inputs F := by
  let t := fst S L
  let l := snd S L
  let neg := l.fst'.prod (bool_not.comp l.snd')
  exact cons' (cons' neg (const [])) t.snd'

private theorem base_poly : ComputableInPolyTime (fun p : State × Literal Nat => base p.1 p.2) Inputs S :=
  (fst S L).fst'.prod source_poly

private theorem search_poly : ComputableInPolyTime (fun p : State × Clause Nat => search p.1 p.2) (encPair S R) B :=
  beq decide_denied_poly (const (encOut := Out) (some false))

attribute [local irreducible] search in
theorem learn_from_poly : ComputableInPolyTime (fun p : State × CNF Nat => learnFrom p.1 p.2) (encPair S F) F := by
  let p := fst (encPair S F) R
  let r := snd (encPair S F) R
  exact filterWithInput (test := fun (p : State × CNF Nat) r => search p.1 r)
    (snd S F) (search_poly.comp (p.fst'.prod r))

attribute [local irreducible] base learnFrom ThreatClosure.threats in
theorem frame_poly : ComputableInPolyTime (fun p : State × Literal Nat => frame p.1 p.2) Inputs F :=
  (listAppend' (fst S F).snd' learn_from_poly).comp (base_poly.prod ThreatClosure.threats_poly)

attribute [local irreducible] frame compileAgainst in
theorem compile_poly : ComputableInPolyTime (fun p : State × Literal Nat => compile p.1 p.2) Inputs S :=
  ThreatClosure.compile_against_poly.comp (id'.prod frame_poly)

attribute [local irreducible] compile ShortRepair.decideState in
theorem mask_poly : ComputableInPolyTime (fun p : State × Literal Nat => mask p.1 p.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (ShortRepair.decideState_poly.comp compile_poly) (const none)

#print axioms mask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch
