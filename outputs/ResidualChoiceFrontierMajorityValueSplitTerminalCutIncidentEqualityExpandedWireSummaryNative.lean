import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSummaryCover
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev K := encList N
private abbrev I := encPair Q K
private abbrev P := encPair Q E
private abbrev O := encOption Q

private theorem mappedPorts_poly :
    ComputableInPolyTime (fun v : Ports.Ends × Nat × Nat => mappedPorts v.1 v.2.1 v.2.2)
      (encPair E E) B := by
  let p := fst E E
  let names := snd E E
  exact bool_or' (bool_and' (beq names.fst' p.fst') (beq names.snd' p.snd'))
    (bool_and' (beq names.fst' p.snd') (beq names.snd' p.fst'))

private theorem templateAlphabet_poly : ComputableInPolyTime templateAlphabet Q K := by
  let pins := snd encForm E
  have raw := cons' pins.fst' (cons' pins.snd' (Pivot.names_poly.comp (fst encForm E)))
  exact (AutarkyProfile.dedup_poly N).comp raw

theorem templateTest_poly {limit : Nat} (g : OrientedWire limit) :
    ComputableInPolyTime (fun v : PortInput × List Nat => templateTest g v.1 v.2) I B := by
  let input := fst Q K
  let word := snd Q K
  have book := (zip N N).comp ((const (templateNames g)).prod word)
  have pick (n : Nat) := Batch.lookup_poly.comp (book.prod (const n))
  have ports := mappedPorts_poly.comp
    (input.snd'.prod ((pick g.gadget.portA).prod (pick g.gadget.portB)))
  have rows := allConst (templateRows g)
    (test := fun (v : PortInput × List Nat) r =>
      v.1.1.contains (Pivot.rename (Batch.lookup ((templateNames g).zip v.2)) r))
    (fun r _ => contains input.fst' ((pick r.1).prod ((pick r.2.1).prod (pick r.2.2))))
  exact bool_and' ports rows

theorem recognizeWire_poly {limit : Nat} (g : OrientedWire limit) :
    ComputableInPolyTime (recognizeWire g) Q B :=
  anyWithInput ((ConsequenceClosure.shortWords_poly N (templateNames g).length).comp templateAlphabet_poly)
    (templateTest_poly g)

theorem inspectWire_poly {limit : Nat} (g : OrientedWire limit) :
    ComputableInPolyTime (inspectWire g) P O := by
  let q := fst Q E
  let ends := snd Q E
  have inside := Ports.Bundle.gathered_poly
  have rows := Ports.body_poly.comp (q.fst'.prod inside)
  have empty : ComputableInPolyTime (List.isEmpty : Form → Bool) encForm B := by fun_prop
  have recognized := (recognizeWire_poly g).comp (rows.prod ends)
  have accepted := bool_and' (bool_not.comp (empty.comp rows)) recognized
  have reduced := Ports.Closure.summarized_poly.comp ((q.prod (ends.prod inside)).prod (const false))
  exact accepted.ite ((optionSome Q).comp reduced) (const none)

private theorem findSome_map {α : Type} (xs : List α) (offer : α → Option Query) :
    xs.findSome? offer = Ports.Closure.firstAvailable (xs.map offer) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : offer a <;> simp [List.findSome?,Ports.Closure.firstAvailable,h] at ih ⊢
    exact ih

theorem selectWire_poly {limit : Nat} (g : OrientedWire limit) :
    ComputableInPolyTime (selectWire g) Q O := by
  have keys : ComputableInPolyTime Ports.Closure.keys Q K := templateAlphabet_poly
  have boundaries := Ports.Closure.pairs_poly.comp keys
  have all := mapWithInput (f := fun (q : Query) p => inspectWire g (q,p)) boundaries (inspectWire_poly g)
  exact (Ports.Closure.firstAvailable_poly.comp all).of_enc_eq (fun q => by
    change O (selectWire g q) = O (Ports.Closure.firstAvailable
      ((Ports.Closure.pairs (Ports.Closure.keys q)).map (fun p => inspectWire g (q,p))))
    rw [selectWire,findSome_map])

def wireStep {limit : Nat} (g : OrientedWire limit) (q : Query) : Query := (selectWire g q).getD q

def wireCore {limit : Nat} (g : OrientedWire limit) (q : Query) : Query := (wireStep g)^[q.1.length] q

private theorem wireStep_pinned {limit : Nat} (g : OrientedWire limit) (q : Query) :
    Pinned (wireStep g q) ↔ Pinned q := by
  cases h : selectWire g q with
  | none => simp [wireStep,h]
  | some out => simpa only [wireStep,h,Option.getD_some] using selectWire_pinned h

theorem wireCore_pinned {limit : Nat} (g : OrientedWire limit) (q : Query) :
    Pinned (wireCore g q) ↔ Pinned q := by
  have it (n : Nat) : Pinned ((wireStep g)^[n] q) ↔ Pinned q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',wireStep_pinned,ih]
  exact it _

theorem wireCore_fixed {limit : Nat} (g : OrientedWire limit) (q : Query) :
    selectWire g (wireCore g q) = none := by
  have it (n : Nat) (q : Query) (bound : q.1.length ≤ n) :
      selectWire g ((wireStep g)^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change selectWire g q = none
      cases h : selectWire g q with
      | none => rfl
      | some out => have short := selectWire_shrinks h; omega
    | succ n ih =>
      cases h : selectWire g q with
      | none =>
        have fixed : wireStep g q = q := by simp [wireStep,h]
        rwa [Function.iterate_fixed fixed]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        have short := selectWire_shrinks h
        rw [wireStep,h,Option.getD_some]
        omega
  exact it _ _ le_rfl

private theorem wireStep_poly {limit : Nat} (g : OrientedWire limit) :
    ComputableInPolyTime (wireStep g) Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) (out : Query) => out)
    (selectWire_poly g) id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : selectWire g q <;> simp [wireStep,h])

private theorem wireStep_bits {limit : Nat} (g : OrientedWire limit) (q : Query) :
    (Q (wireStep g q)).length ≤ (Q q).length := by
  cases h : selectWire g q with
  | none => simp [wireStep,h]
  | some out =>
    rw [wireStep,h,Option.getD_some]
    obtain ⟨p,_,one⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨_,_,rfl⟩ := inspectWire_facts one
    exact Ports.Closure.summarized_bits q p (Ports.Bundle.gathered q p) false

theorem wireCore_poly {limit : Nat} (g : OrientedWire limit) :
    ComputableInPolyTime (wireCore g) Q Q :=
  iterate_of_bounded_growth ((length_list encTriple).comp (fst encForm E)) id' (wireStep_poly g) (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using wireStep_bits g q)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
