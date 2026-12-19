import ResidualChoiceTernaryTableNative
import ResidualChoiceWidthTwoContraction
import ResidualPhaseChoiceHellyLocalCNF

namespace CanonicalResidual.ProjectionWidth.ChoicePair.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (State Model Unique)

theorem decideTable_total {s : State} {r : Domain} {p : Boundary}
    (resolved : ∀ t ∈ table s r p, ∃ b,finishEntry s r t = some b) :
    ∃ b,decideTable s r p = some b := by
  let rs := outcomes s r p
  by_cases yes : rs.contains (some false) = true
  · refine ⟨false,?_⟩
    change (if rs.contains (some false) then some false else if rs.all (· == some true) then some true else none) = some false
    simp only [yes,ite_true]
  · have no : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro val hv
      obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp hv
      obtain ⟨b,found⟩ := resolved entry listed
      cases b with
      | false => exact (yes (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨entry,listed,found⟩))).elim
      | true => simp [found]
    refine ⟨true,?_⟩
    change (if rs.contains (some false) then some false else if rs.all (· == some true) then some true else none) = some true
    simp only [ite_eq_right yes,no,ite_true]

theorem decideTable_of_widthTwo {s : State} {r : Domain} {p : Boundary} (unique : Unique s)
    (shape : ∀ t ∈ table s r p,ChoicePair.HasWidthTwo (lock s r t)) :
    ∃ b,decideTable s r p = some b :=
  decideTable_total (fun t ht => ChoicePair.sweep_decides_widthTwo (lock_unique unique) (shape t ht))

theorem decideTable_total_four {s : State} {r : Domain} {p : Boundary} (unique : Unique s)
    (used : r ∈ s.1) (few : s.1.length ≤ 4) : ∃ b,decideTable s r p = some b := by
  apply decideTable_total
  intro t _
  have removed : (others s.1 r).length < s.1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,used,by simp⟩
  have left : (lock s r t).1.length ≤ 3 := by
    change ((others s.1 r).map (lockRow t)).length ≤ 3
    rw [List.length_map]
    omega
  apply ChoicePair.sweep_decides_degreeTwo (lock_unique unique)
  intro d hd
  have excludesSelf : (others (lock s r t).1 d).length < (lock s r t).1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨d,hd,by simp⟩
  have neighbors : (ChoicePair.neighbors (lock s r t).2 d (others (lock s r t).1 d)).length ≤
      (others (lock s r t).1 d).length := List.length_filter_le ..
  exact decide_eq_true (by omega)

def finish (s : State) : Option Bool :=
  match ChoicePair.decideResidual s with
  | some b => some b
  | none => resume s

private theorem finish_exact {s : State} {b : Bool} (unique : Unique s) (hit : finish s = some b) :
    b = true ↔ ¬ Model s := by
  cases solved : ChoicePair.decideResidual s with
  | none => exact resume_exact unique (by simpa [finish,solved] using hit)
  | some c => exact ChoicePair.residual_exact (solved.trans (by simpa [finish,solved] using hit))

def follow (s : State) : Option Bool :=
  match ChoicePair.decideResidual s with
  | some b => some b
  | none => finish (ChoiceHelly.Local.sweep s)

private theorem binary_unique {s : State} (unique : Unique s) : Unique (ChoicePair.sweep s) := by
  have iterated (n : Nat) : Unique (ChoicePair.advance^[n] s) := by
    induction n with
    | zero => exact unique
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (ChoicePair.advance_exact ih).1
  exact iterated s.1.length

private theorem helly_unique {s : State} (unique : Unique s) : Unique (ChoiceHelly.Local.sweep s) := by
  rw [ChoiceHelly.Local.sweep_eq]
  have iterated (n : Nat) : Unique (ChoiceHelly.advance^[n] s) := by
    induction n with
    | zero => exact unique
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (ChoiceHelly.advance_exact ih).1
  exact iterated s.1.length

theorem follow_exact {s : State} {b : Bool} (unique : Unique s) (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  cases solved : ChoicePair.decideResidual s with
  | none =>
    have out : finish (ChoiceHelly.Local.sweep s) = some b := by simpa [follow,solved] using hit
    exact (finish_exact (helly_unique unique) out).trans (not_congr (ChoiceHelly.Local.sweep_exact unique))
  | some c => exact ChoicePair.residual_exact (solved.trans (by simpa [follow,solved] using hit))

def run (summary rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked summary [] then some true
  else follow (ChoicePair.sweep (ChoicePair.start summary rows))

theorem run_congr {left right : CNF Nat} {alphabet : List (Literal Nat)} {rows : CNF Nat}
    (scope : ChoiceLeaf.Within alphabet rows)
    (same : ∀ pins : List (Literal Nat),pins.length ≤ 2 → pins ⊆ alphabet →
      BinaryAffine.blocked left pins = BinaryAffine.blocked right pins) : run left rows = run right rows := by
  rw [run,run,same [] (Nat.zero_le _) (List.nil_subset _),ChoicePair.start_congr scope same]

theorem run_exact {base rows : CNF Nat} (thin : ∀ r ∈ base,r.length ≤ 2)
    {names : List (Literal Nat)} (scope : ChoiceLeaf.Scoped names rows) {b : Bool}
    (out : run (BinaryAffine.summary base names) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let cache := BinaryAffine.summary base names
  let seed := ChoicePair.start cache rows
  have unique : Unique seed := ChoicePair.start_unique cache rows
  change (if BinaryAffine.blocked cache [] then some true else follow (ChoicePair.sweep seed)) = some b at out
  by_cases blocked : BinaryAffine.blocked cache [] = true
  · rw [ite_eq_left blocked] at out
    cases Option.some.inj out
    have no := (BinaryAffine.summary_blocks_iff thin (names := names) (pins := []) (by simp)).mp blocked
    exact ⟨fun _ ⟨a,baseModel,_⟩ => no ⟨a,baseModel,by simp [BoundaryStates.Fits]⟩,fun _ => rfl⟩
  · rw [ite_eq_right blocked] at out
    obtain ⟨a,baseModel,_⟩ :=
      (ChoicePath.unblocked_iff thin (names := names) (pins := []) (by simp)).mp (Bool.eq_false_iff.mpr blocked)
    exact (follow_exact (binary_unique unique) out).trans (not_congr
      ((ChoicePair.sweep_exact unique).trans (ChoicePair.start_exact thin ⟨a,baseModel⟩ scope)))

private abbrev L := BatchBinary.encLit
private abbrev D := encPair BatchBinary.encRow encUnary
private abbrev V := encPair encUnary L
private abbrev S := encPair (encList D) (encList (encPair V V))
private abbrev O := encOption encBool

private theorem finish_poly : ComputableInPolyTime finish S O := by
  have work := optionElimWithInput (body := fun (_ : State) b => some b)
    ChoicePair.decideResidual_poly resume_poly ((optionSome encBool).comp (snd S encBool))
  exact work.of_enc_eq (fun s => by cases solved : ChoicePair.decideResidual s <;> simp [finish,solved])

theorem follow_poly : ComputableInPolyTime follow S O := by
  have work := optionElimWithInput (body := fun (_ : State) b => some b)
    ChoicePair.decideResidual_poly (finish_poly.comp ChoiceHelly.Local.sweep_poly)
    ((optionSome encBool).comp (snd S encBool))
  exact work.of_enc_eq (fun s => by cases solved : ChoicePair.decideResidual s <;> simp [follow,solved])

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) (encPair encCNF encCNF) O := by
  have blocked := BinaryAffine.blocked_poly.comp
    ((fst encCNF encCNF).prod (const (encOut := BatchBinary.encRow) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp (ChoicePair.sweep_poly.comp ChoicePair.start_poly))

end CanonicalResidual.ProjectionWidth.ChoicePair.Ternary

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open GuardQuotient (table)

def rawTernary (f : CNF Nat) : Option Bool :=
  let q := rawQuery f
  ChoicePair.Ternary.run (table q) q.2.1

theorem rawTernary_exact {f : CNF Nat} {b : Bool} (out : rawTernary f = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  let q := rawQuery f
  have scope : ChoiceLeaf.Scoped (Guarded.alphabet q) q.2.1 := by
    intro r hr l hl
    obtain ⟨v,polarity⟩ := l
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),polarity,hl⟩))
  have meaning : ChoiceLeaf.Models q.1 q.2.1 ↔ f.Satisfiable := by
    constructor
    · rintro ⟨a,base,rows⟩
      exact ⟨a,(rawQuery_exact f a).mp ⟨base,rows,[],List.mem_cons_self,by simp [BoundaryStates.Fits]⟩⟩
    · rintro ⟨a,yes⟩
      have h := (rawQuery_exact f a).mpr yes
      exact ⟨a,h.1,h.2.1⟩
  exact (ChoicePair.Ternary.run_exact (BinaryAffine.binaryCore_width f) scope out).trans (not_congr meaning)

theorem rawTernary_poly : ComputableInPolyTime rawTernary encCNF (encOption encBool) :=
  (ChoicePair.Ternary.run_poly.comp (GuardQuotient.table_poly.prod
    (snd encCNF (encPair encCNF FourCube.encQuad)).fst')).comp rawQuery_poly

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs
