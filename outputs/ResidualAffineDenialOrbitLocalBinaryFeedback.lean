import ResidualBinarySaturationOrder
import ResidualBinarySaturationIncrementalNative
import ResidualAffineDenialOrbitProjectionLinearBarrier
import ResidualSemanticSupportFloodClosureNative

/-! Add binary facts learned by shortening conditioned ternary rows.
The raw entry finds all candidate scopes and reuses them for both passes. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open CanonicalResidual.AffinePrivateDenialPair
open AffineComparison (rawQuery)

set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

def rejectCore (f : CNF Nat) : Bool := LocalBinary.Incremental.rejects f

theorem rejectCore_reference (f : CNF Nat) :
    rejectCore f = !(TwoSAT.solve (LocalBinary.saturate f).1) := LocalBinary.Incremental.rejects_eq f

theorem core_rejects_iff (f : CNF Nat) :
    rejectCore f = true ↔ ¬ (LocalBinary.saturate f).1.Satisfiable := by
  have width := (LocalBinary.saturate_preserves f (fun _ => false)).1
  have exact := (TwoSAT.solve_eq_true_iff _).trans (and_iff_right width)
  rw [rejectCore_reference]
  cases verdict : TwoSAT.solve (LocalBinary.saturate f).1 <;> simp [exact.symm,verdict]

theorem core_sound {f : CNF Nat} (reject : rejectCore f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,fit⟩
  have model := (LocalBinary.saturate_preserves f a).2.trans fit
  have core : (LocalBinary.saturate f).1.eval a = true := by
    simp only [LocalBinary.output,CNF.eval_append,Bool.and_eq_true] at model
    exact model.1
  exact (core_rejects_iff f).mp reject ⟨a,core⟩

theorem core_monotone {f g : CNF Nat} (inc : f ⊆ g) (reject : rejectCore f = true) :
    rejectCore g = true := by
  apply (core_rejects_iff g).mpr
  rintro ⟨a,fit⟩
  exact (core_rejects_iff f).mp reject ⟨a,LocalBinary.saturated_binary_monotone inc a fit⟩

private def pins (s : Scope) (bits : Bool × Bool) : Clause Nat :=
  [(s.1,bits.1),(s.2,bits.2)]

def cut (f : CNF Nat) (s : Scope) (bits : Bool × Bool) : Bool :=
  decide (s.1 < s.2) && rejectCore (f.restrictList (pins s bits))

theorem cut_sound {f : CNF Nat} {s : Scope} {bits : Bool × Bool}
    (bad : cut f s bits = true) {a : Nat → Bool} (fits : f.eval a = true) :
    (clause s bits).eval a = true := by
  have test := Bool.and_eq_true_iff.mp bad
  by_contra no
  have matchBits := (clause_false s bits a).mp (Bool.eq_false_iff.mpr no)
  have distinct : ((pins s bits).map Prod.fst).Nodup := by
    simp [pins,Nat.ne_of_lt (of_decide_eq_true test.1)]
  have model := (CNF.satisfiable_restrictList_iff f distinct).mpr ⟨a,fun l hl => ?_,fits⟩
  · exact core_sound test.2 model
  · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact matchBits.1
    · exact matchBits.2

private theorem restrictList_mono {f g : CNF Nat} (inc : f ⊆ g) (ps : Clause Nat) :
    f.restrictList ps ⊆ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => exact inc
  | cons l ls ih => exact ih (Probe.restrict_mono inc l.1 l.2)

theorem cut_monotone {f g : CNF Nat} (inc : f ⊆ g) {s : Scope} {bits : Bool × Bool}
    (bad : cut f s bits = true) : cut g s bits = true :=
  Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp bad).1,
    core_monotone (restrictList_mono inc _) (Bool.and_eq_true_iff.mp bad).2⟩

def batch (f : CNF Nat) (scopes : List Scope) : CNF Nat :=
  scopes.flatMap fun s => (choices.filter (cut f s)).map (clause s)

theorem batch_mem {f : CNF Nat} {scopes : List Scope} {r : Clause Nat} :
    r ∈ batch f scopes ↔ ∃ s ∈ scopes, ∃ bits ∈ choices, cut f s bits = true ∧ clause s bits = r := by
  simp only [batch,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨s,hs,bits,⟨hb,refutes⟩,rfl⟩
    exact ⟨s,hs,bits,hb,refutes,rfl⟩
  · rintro ⟨s,hs,bits,hb,refutes,rfl⟩
    exact ⟨s,hs,bits,⟨hb,refutes⟩,rfl⟩

theorem batch_sound (f : CNF Nat) (scopes : List Scope) {a : Nat → Bool} (fit : f.eval a = true) :
    (batch f scopes).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,_,bits,_,test,rfl⟩ := batch_mem.mp hr
  exact cut_sound test fit

theorem batch_monotone {f g : CNF Nat} {first second : List Scope}
    (inc : f ⊆ g) (sub : first ⊆ second) : batch f first ⊆ batch g second := by
  intro r hr
  obtain ⟨s,hs,bits,hb,yes,rfl⟩ := batch_mem.mp hr
  exact batch_mem.mpr ⟨s,sub hs,bits,hb,cut_monotone inc yes,rfl⟩

def add (f : CNF Nat) (scopes : List Scope) : CNF Nat := f ++ batch f scopes

theorem add_exact (f : CNF Nat) (scopes : List Scope) (a : Nat → Bool) :
    (add f scopes).eval a = true ↔ f.eval a = true := by
  rw [add,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun fits => ⟨fits,batch_sound f scopes fits⟩⟩

theorem add_monotone {f g : CNF Nat} {first second : List Scope}
    (inc : f ⊆ g) (sub : first ⊆ second) : add f first ⊆ add g second := by
  intro r hr
  rcases List.mem_append.mp hr with original | learned
  · exact List.mem_append_left _ (inc original)
  · exact List.mem_append_right _ (batch_monotone inc sub learned)

def scheduled (f : CNF Nat) (first second : List Scope) : Bool :=
  rejectCore (add (add f first) second)

theorem scheduled_sound {f : CNF Nat} {first second : List Scope} (bad : scheduled f first second = true) :
    ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  exact core_sound bad ⟨a,(add_exact ..).mpr ((add_exact ..).mpr ha)⟩

def allScopes (f : CNF Nat) : List Scope := orderedPairs f.distinctVars

def rejects (f : CNF Nat) : Bool :=
  let scopes := allScopes f
  scheduled f scopes scopes

theorem rejects_sound {f : CNF Nat} (bad : rejects f = true) : ¬ f.Satisfiable := scheduled_sound bad

theorem rejects_of_schedule {f : CNF Nat} {first second : List Scope}
    (includedFirst : first ⊆ allScopes f) (includedSecond : second ⊆ allScopes f)
    (verified : scheduled f first second = true) : rejects f = true :=
  core_monotone (add_monotone (add_monotone (fun _ => id) includedFirst) includedSecond) verified

def run (f : CNF Nat) : Option Bool :=
  if rejects f then some false else CollectiveCover.closureRun (rawQuery f)

private theorem closure_answer {f : CNF Nat} {b : Bool}
    (answer : CollectiveCover.closureRun (rawQuery f) = some b) :
    b = true ↔ f.Satisfiable := by
  rw [CollectiveCover.closureRun_exact answer]
  apply exists_congr
  intro a
  exact (BranchHullExit.encode_exact (f,[]) a).trans (by simp [AffineDenialHullFeedback.Models])

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  unfold run at answer
  split at answer
  · rename_i bad
    obtain rfl := (Option.some.inj answer).symm
    simp [rejects_sound bad]
  · exact closure_answer answer

theorem run_retains {f : CNF Nat} {b : Bool} (answer : CollectiveCover.closureRun (rawQuery f) = some b) :
    run f = some b := by
  cases h : rejects f with
  | false => simp [run,h,answer]
  | true =>
    have verdict : b = false := Bool.eq_false_iff.mpr (fun yes => rejects_sound h ((closure_answer answer).mp yes))
    simp [run,h,verdict]

private abbrev B := encBool
private abbrev N := encNat
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair N N
private abbrev Ss := encList S
private abbrev Bits := encPair B B

theorem rejectCore_poly : ComputableInPolyTime rejectCore C B :=
  LocalBinary.Incremental.rejects_poly

private theorem pins_poly : ComputableInPolyTime (fun p : Scope × (Bool × Bool) => pins p.1 p.2)
    (encPair S Bits) R := by
  let p := fst S Bits
  let b := snd S Bits
  exact cons' (p.fst'.prod b.fst') (cons' (p.snd'.prod b.snd') (const []))

private theorem clause_poly : ComputableInPolyTime (fun p : Scope × (Bool × Bool) => clause p.1 p.2)
    (encPair S Bits) R := by
  let p := fst S Bits
  let b := snd S Bits
  exact cons' (p.fst'.prod (bool_not.comp b.fst')) (cons' (p.snd'.prod (bool_not.comp b.snd')) (const []))

private theorem cut_poly : ComputableInPolyTime (fun p : (CNF Nat × Scope) × (Bool × Bool) => cut p.1.1 p.1.2 p.2)
    (encPair (encPair C S) Bits) B := by
  let p := fst (encPair C S) Bits
  let b := snd (encPair C S) Bits
  let scope := p.snd'
  let valid := binary_lt' scope.fst' scope.snd'
  let ps := pins_poly.comp (scope.prod b)
  let q := SemanticSupport.FloodClosure.restrictList_poly.comp (p.fst'.prod ps)
  exact bool_and' valid (rejectCore_poly.comp q)

private theorem batch_poly : ComputableInPolyTime (fun p : CNF Nat × List Scope => batch p.1 p.2)
    (encPair C Ss) C := by
  let X := encPair C Ss
  let Y := encPair C S
  have chosen := filterWithInput (encIn := Y) (encA := Bits)
    (test := fun (p : CNF Nat × Scope) bits => cut p.1 p.2 bits) (const choices) cut_poly
  have produce := mapWithInput (encIn := Y) (encA := Bits) (encB := R)
    (f := fun (p : CNF Nat × Scope) bits => clause p.2 bits)
    chosen (clause_poly.comp ((fst Y Bits).snd'.prod (snd Y Bits)))
  exact flatMapWithInput (snd C Ss) (produce.comp ((fst X S).fst'.prod (snd X S)))

private theorem add_poly : ComputableInPolyTime (fun p : CNF Nat × List Scope => add p.1 p.2)
    (encPair C Ss) C := listAppend' (fst C Ss) batch_poly

private theorem allScopes_poly : ComputableInPolyTime allScopes C Ss :=
  orderedPairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)

attribute [local irreducible] add rejectCore allScopes in
theorem rejects_poly : ComputableInPolyTime rejects C B := by
  let s := snd C Ss
  let first := add_poly
  let second := add_poly.comp (first.prod s)
  exact (rejectCore_poly.comp second).comp (id'.prod allScopes_poly)

attribute [local irreducible] rejects CollectiveCover.closureRun in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have raw : ComputableInPolyTime rawQuery C (encPair G (encList G)) :=
    BranchHullExit.encode_poly.comp (id'.prod (const (encOut := encList G) []))
  exact rejects_poly.ite (const (some false)) (CollectiveCover.closureRun_poly.comp raw)

#print axioms rejectCore_reference
#print axioms cut_sound
#print axioms rejects_of_schedule
#print axioms run_exact
#print axioms run_retains
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
