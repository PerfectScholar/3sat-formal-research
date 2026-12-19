import ResidualRecursiveSeparatorGuardCycleContraction
import ResidualPhaseChoicePairFixture

/-! Share the binary context between pair refutation, contraction and recursive separation. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Guarded (Query)
open GuardQuotient (table)

def withContraction (k : Nat) (p : Query × CNF Nat) : Option Bool :=
  if refutes p then some false else
    match ChoicePair.run p.2 p.1.2.1 with
    | some rejected => some (!rejected)
    | none => decideQuery k (GuardQuotient.mergeUsing p)

def decideWithContraction (k : Nat) (f : CNF Nat) : Option Bool :=
  let q := rawQuery f
  withContraction k (q,table q)

private theorem scoped_literal {q : Query} {r : Clause Nat} (hr : r ∈ q.2.1) {l : Literal Nat} (hl : l ∈ r) :
    Unate.flip l ∈ Guarded.alphabet q := by
  obtain ⟨v,b⟩ := l
  exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),b,hl⟩))

private theorem raw_models (f : CNF Nat) : ChoiceLeaf.Models (rawQuery f).1 (rawQuery f).2.1 ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,base,guards⟩
    exact ⟨a,(rawQuery_exact f a).mp
      ⟨base,guards,[],List.mem_cons_self,by simp [BoundaryStates.Fits]⟩⟩
  · rintro ⟨a,good⟩
    have model := (rawQuery_exact f a).mpr good
    exact ⟨a,model.1,model.2.1⟩

theorem raw_contraction_exact {f : CNF Nat} {b : Bool}
    (proof : ChoicePair.run (table (rawQuery f)) (rawQuery f).2.1 = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  have scope : ChoiceLeaf.Scoped (Guarded.alphabet (rawQuery f)) (rawQuery f).2.1 :=
    fun _ hr _ hl => scoped_literal hr hl
  exact (ChoicePair.run_exact (BinaryAffine.binaryCore_width f) scope proof).trans (not_congr (raw_models f))

private theorem raw_pair_sound {f : CNF Nat} (hit : refutes (rawQuery f,table (rawQuery f)) = true) :
    ¬ f.Satisfiable := fun ⟨a,good⟩ =>
  refutes_sound (BinaryAffine.binaryCore_width f) hit ⟨a,(rawQuery_exact f a).mpr good⟩

theorem decideWithContraction_exact {k : Nat} {f : CNF Nat} {b : Bool}
    (out : decideWithContraction k f = some b) : b = true ↔ f.Satisfiable := by
  let q := rawQuery f
  change withContraction k (q,table q) = some b at out
  by_cases short : refutes (q,table q) = true
  · have bit : false = b := Option.some.inj (by simpa only [withContraction,short,ite_true] using out)
    subst b
    have unsat := raw_pair_sound short
    simp [unsat]
  · cases contracted : ChoicePair.run (table q) q.2.1 with
    | none =>
      have found : GuardQuotient.decideMerged k q = some b := by
        simpa only [withContraction,ite_eq_right short,contracted,GuardQuotient.decideMerged,
          GuardQuotient.merge] using out
      exact (GuardQuotient.decideMerged_exact found).trans (exists_congr (rawQuery_exact f))
    | some c =>
      have bit : (!c) = b := Option.some.inj (by simpa only [withContraction,ite_eq_right short,contracted] using out)
      have exactC := raw_contraction_exact (f := f) contracted
      subst b
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      exact (not_congr exactC).trans not_not

theorem decideWithContraction_of_contraction {k : Nat} {f : CNF Nat} {b : Bool}
    (out : ChoicePair.run (table (rawQuery f)) (rawQuery f).2.1 = some b) :
    decideWithContraction k f = some (!b) := by
  by_cases short : refutes (rawQuery f,table (rawQuery f)) = true
  · have bTrue := (raw_contraction_exact out).mpr (raw_pair_sound short)
    simp [decideWithContraction,withContraction,short,bTrue]
  · simp only [decideWithContraction,withContraction,ite_eq_right short,out]

theorem decideWithContraction_of_degreeTwo {k : Nat} {f : CNF Nat}
    (degree : ChoicePair.DegreeTwo (ChoicePair.start (table (rawQuery f)) (rawQuery f).2.1)) :
    ∃ b,decideWithContraction k f = some b := by
  obtain ⟨b,out⟩ := ChoicePair.run_decides_degreeTwo degree
  exact ⟨!b,decideWithContraction_of_contraction out⟩

private abbrev C := encCNF
private abbrev G := Guarded.encQuery
private abbrev P := encPair G C

theorem withContraction_poly (k : Nat) : ComputableInPolyTime (withContraction k) P (encOption encBool) := by
  have lookup := ChoicePair.run_poly.comp ((snd G C).prod (fst G C).snd'.fst')
  have fallback := (decideQuery_poly k).comp GuardQuotient.mergeUsing_poly
  have returnBit := (optionSome encBool).comp (bool_not.comp (snd P encBool))
  have step := optionElimWithInput (body := fun (_ : Query × CNF Nat) b => some (!b))
    lookup fallback returnBit
  apply (refutes_poly.ite (const (some false)) step).of_enc_eq
  intro p
  cases refuted : refutes p <;> cases chosen : ChoicePair.run p.2 p.1.2.1 <;>
    simp [withContraction,refuted,chosen]

theorem decideWithContraction_poly (k : Nat) :
    ComputableInPolyTime (decideWithContraction k) C (encOption encBool) :=
  ((withContraction_poly k).comp (id'.prod GuardQuotient.table_poly)).comp rawQuery_poly

private theorem guards_wide {n : Nat} {rows : CNF Nat} (sub : rows ⊆ DepthExamples.guards (n+1)) :
    ∀ r ∈ rows,2 < r.length := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub hr)
  simp [DepthExamples.triple]

private theorem raw_cycle_run_agrees {n : Nat} {rows : CNF Nat}
    (sub : rows ⊆ DepthExamples.guards (n+1)) :
    ChoicePair.run (table (rawQuery (Cycle.frame n ++ rows))) (rawQuery (Cycle.frame n ++ rows)).2.1 =
      ChoicePair.run (table (Cycle.query n)) rows := by
  let q : Query := (Cycle.frame n,rows,([],[],[],[]))
  have packed : rawQuery (Cycle.frame n ++ rows) = q :=
    rawQuery_of_parts (Cycle.frame_binary n) (guards_wide sub)
  rw [packed]
  change ChoicePair.run (table q) rows = ChoicePair.run (table (Cycle.query n)) rows
  have within : ChoiceLeaf.Within rows.flatten rows := fun r hr _ hl => List.mem_flatten.mpr ⟨r,hr,hl⟩
  apply ChoicePair.run_congr within
  intro pins _ pinSubset
  have here (l : Literal Nat) (hl : l ∈ pins) : Unate.flip l ∈ Guarded.alphabet q := by
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp (pinSubset hl)
    exact scoped_literal hr hl
  have before (l : Literal Nat) (hl : l ∈ pins) : Unate.flip l ∈ Guarded.alphabet (Cycle.query n) := by
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp (pinSubset hl)
    exact scoped_literal (sub hr) hl
  apply Bool.eq_iff_iff.mpr
  exact (BinaryAffine.summary_blocks_iff (Cycle.frame_binary n) here).trans
    (BinaryAffine.summary_blocks_iff (Cycle.frame_binary n) before).symm

theorem raw_cycle_contracted {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (order : rows.Perm (DepthExamples.guards (n+1))) :
    ChoicePair.run (table (rawQuery (Cycle.frame n ++ rows))) (rawQuery (Cycle.frame n ++ rows)).2.1 = some true :=
  (raw_cycle_run_agrees order.subset).trans (Cycle.contraction_refutes_on_permutation pos order)

theorem raw_cycle_with_contraction {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (order : rows.Perm (DepthExamples.guards (n+1))) :
    decideWithContraction 0 (Cycle.frame n ++ rows) = some false :=
  decideWithContraction_of_contraction (raw_cycle_contracted pos order)

theorem raw_cycle_fragment_with_contraction {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (sub : rows ⊆ DepthExamples.guards (n+1)) (unique : rows.Nodup) (smaller : rows.length < n+1) :
    decideWithContraction 0 (Cycle.frame n ++ rows) = some true :=
  decideWithContraction_of_contraction
    ((raw_cycle_run_agrees sub).trans (Cycle.contraction_accepts_fragment pos sub unique smaller))

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs
