import ResidualPhaseChoiceHellyLocalNative
import ResidualRecursiveSeparatorGuardContractionCNF

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Guarded (Query)
open GuardQuotient (table)

def withLocalHelly (k : Nat) (p : Query × CNF Nat) : Option Bool :=
  if refutes p then some false else
    match ChoiceHelly.Local.run p.2 p.1.2.1 with
    | some rejected => some (!rejected)
    | none => decideQuery k (GuardQuotient.mergeUsing p)

def decideWithLocalHelly (k : Nat) (f : CNF Nat) : Option Bool :=
  let q := rawQuery f
  withLocalHelly k (q,table q)

theorem raw_localHelly_exact {f : CNF Nat} {b : Bool}
    (out : ChoiceHelly.Local.run (table (rawQuery f)) (rawQuery f).2.1 = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  let q := rawQuery f
  have visible : ChoiceLeaf.Scoped (Guarded.alphabet q) q.2.1 := by
    intro r hr l hl
    obtain ⟨v,sign⟩ := l
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),sign,hl⟩))
  have source : ChoiceLeaf.Models q.1 q.2.1 ↔ f.Satisfiable := by
    constructor
    · rintro ⟨a,base,guards⟩
      exact ⟨a,(rawQuery_exact f a).mp
        ⟨base,guards,[],List.mem_cons_self,by simp [BoundaryStates.Fits]⟩⟩
    · rintro ⟨a,yes⟩
      have witness := (rawQuery_exact f a).mpr yes
      exact ⟨a,witness.1,witness.2.1⟩
  exact (ChoiceHelly.Local.run_exact (BinaryAffine.binaryCore_width f) visible out).trans (not_congr source)

private theorem raw_refutation {f : CNF Nat} (hit : refutes (rawQuery f,table (rawQuery f)) = true) :
    ¬ f.Satisfiable := fun ⟨a,yes⟩ =>
  refutes_sound (BinaryAffine.binaryCore_width f) hit ⟨a,(rawQuery_exact f a).mpr yes⟩

theorem decideWithLocalHelly_exact {f : CNF Nat} {k : Nat} {b : Bool}
    (out : decideWithLocalHelly k f = some b) : b = true ↔ f.Satisfiable := by
  let q := rawQuery f
  change withLocalHelly k (q,table q) = some b at out
  by_cases short : refutes (q,table q) = true
  · have bit : false = b := Option.some.inj (by simpa only [withLocalHelly,short,ite_true] using out)
    subst b
    have impossible := raw_refutation short
    simp [impossible]
  · cases contracted : ChoiceHelly.Local.run (table q) q.2.1 with
    | none =>
      have found : GuardQuotient.decideMerged k q = some b := by
        simpa only [withLocalHelly,ite_eq_right short,contracted,GuardQuotient.decideMerged,
          GuardQuotient.merge] using out
      exact (GuardQuotient.decideMerged_exact found).trans (exists_congr (rawQuery_exact f))
    | some c =>
      have bit : (!c) = b := Option.some.inj (by simpa only [withLocalHelly,ite_eq_right short,contracted] using out)
      have truth := raw_localHelly_exact (f := f) contracted
      subst b
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      exact (not_congr truth).trans not_not

theorem decideWithLocalHelly_of_run {k : Nat} {f : CNF Nat} {b : Bool}
    (out : ChoiceHelly.Local.run (table (rawQuery f)) (rawQuery f).2.1 = some b) :
    decideWithLocalHelly k f = some (!b) := by
  by_cases short : refutes (rawQuery f,table (rawQuery f)) = true
  · have bit := (raw_localHelly_exact out).mpr (raw_refutation short)
    simp [decideWithLocalHelly,withLocalHelly,short,bit]
  · simp only [decideWithLocalHelly,withLocalHelly,ite_eq_right short,out]

private abbrev C := encCNF
private abbrev G := Guarded.encQuery
private abbrev P := encPair G C

theorem withLocalHelly_poly (k : Nat) : ComputableInPolyTime (withLocalHelly k) P (encOption encBool) := by
  have rel := ChoiceHelly.Local.run_poly.comp ((snd G C).prod (fst G C).snd'.fst')
  have fallback := (decideQuery_poly k).comp GuardQuotient.mergeUsing_poly
  have returnBit := (optionSome encBool).comp (bool_not.comp (snd P encBool))
  have work := optionElimWithInput (body := fun (_ : Query × CNF Nat) b => some (!b)) rel fallback returnBit
  apply (refutes_poly.ite (const (some false)) work).of_enc_eq
  intro p
  cases short : refutes p <;> cases answer : ChoiceHelly.Local.run p.2 p.1.2.1 <;>
    simp [withLocalHelly,short,answer]

theorem decideWithLocalHelly_poly (k : Nat) :
    ComputableInPolyTime (decideWithLocalHelly k) C (encOption encBool) :=
  ((withLocalHelly_poly k).comp (id'.prod GuardQuotient.table_poly)).comp rawQuery_poly

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs
