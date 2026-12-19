import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresQuotient
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsScheduleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires

open SignedSharing (Form Triple encForm encTriple)
open Ports.Closure (cleaned cleanStep quotient)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev F := encForm
private abbrev T := encTriple
private abbrev H := encPair F T
private abbrev P := encPair T T
private abbrev O := encOption Q

theorem tailOf_poly : ComputableInPolyTime (fun p : Triple × Nat => tailOf p.1 p.2)
    (encPair T N) (encOption N) := by
  let r := (fst T N).snd'
  let x := snd T N
  let t := optionSome N
  refine ((beq r.fst' x).ite (t.comp r.snd')
    ((beq r.snd' x).ite (t.comp r.fst') (const none))).of_enc_eq ?_
  rintro ⟨r,x⟩
  by_cases h : r.2.1 = x <;> by_cases h' : r.2.2 = x <;> simp [tailOf,h,h']

theorem wire_poly : ComputableInPolyTime (fun p : Triple × Triple => wire p.1 p.2) P B := by
  let r := fst T T
  let s := snd T T
  have l := tailOf_poly.comp (r.prod s.fst')
  have h := tailOf_poly.comp (s.prod r.fst')
  have test : ComputableInPolyTime (fun p : Triple × Triple => (tailOf p.1 p.2.1).isSome) P B := by
    have run := optionElimWithInput (encC := B) (body := fun (_ : Triple × Triple) (_ : Nat) => true)
      l (const false) (const true)
    exact run.of_enc_eq (fun p => by cases x : tailOf p.1 p.2.1 <;> simp [x])
  exact bool_and' (bool_and' (ComputableInPolyTime.bne r.fst' s.fst') test) (beq l h)

private theorem candidate_poly : ComputableInPolyTime
    (fun p : Form × Triple => p.1.find? (wire p.2)) H (encOption T) := by
  let x := (fst H T).snd'
  let y := snd H T
  exact findWithInput (test := fun (p : Form × Triple) s => wire p.2 s) (fst F T)
    (wire_poly.comp (x.prod y))

theorem first_poly : ComputableInPolyTime first F (encOption P) := by
  have test : ComputableInPolyTime (fun p : Form × Triple => (p.1.find? (wire p.2)).isSome) H B := by
    have run := optionElimWithInput (encC := B) (body := fun (_ : Form × Triple) (_ : Triple) => true)
      candidate_poly (const false) (const true)
    exact run.of_enc_eq (fun p => by cases p.1.find? (wire p.2) <;> simp)
  have a := findWithInput (test := fun (f : Form) r => (f.find? (wire r)).isSome) id' test
  have keep := (optionSome P).comp (((fst H T).snd').prod (snd H T))
  have map := optionElimWithInput (body := fun (p : Form × Triple) s => some (p.2,s))
    candidate_poly (const none) keep
  have out := optionElimWithInput (body := fun (f : Form) r => (f.find? (wire r)).elim none fun s => some (r,s))
    a (const none) map
  refine out.of_enc_eq ?_
  intro f
  cases h : f.find? (fun r => (f.find? (wire r)).isSome) with
  | none => simp [first,h]
  | some r => cases h' : f.find? (wire r) <;> simp [first,h,h']

theorem mergePair_poly : ComputableInPolyTime (fun p : Query × (Triple × Triple) => mergePair p.1 p.2)
    (encPair Q P) Q := by
  let q := fst Q P
  let p := snd Q P
  have reduced := Ports.Closure.quotient_poly.comp (q.prod (p.fst'.fst'.prod p.snd'.fst'))
  let a := fst N E
  let b := snd N E
  have taut : ComputableInPolyTime Ports.Closure.tautology T B :=
    bool_or' (beq a b.fst') (beq a b.snd')
  have clean : ComputableInPolyTime cleaned F F := filter (bool_not.comp taut)
  exact (clean.comp reduced.fst').prod reduced.snd'

theorem mergePair_bits (q : Query) (p : Triple × Triple) : (Q (mergePair q p)).length ≤ (Q q).length := by
  let out := quotient q (p.1.1,p.2.1)
  have rows := length_encList_sublist T (Ports.Closure.cleaned_sublist out.1)
  have cleanedBits : (Q (cleaned out.1,out.2)).length ≤ (Q out).length := by
    change (encForm (cleaned out.1)).length ≤ (encForm out.1).length at rows
    simp only [Q,length_encPair]
    omega
  exact cleanedBits.trans (Ports.Closure.quotient_bits ..)

theorem select_poly : ComputableInPolyTime select Q O := by
  have wire := first_poly.comp (fst F E)
  have reduced := optionElimWithInput (body := fun (q : Query) p => some (mergePair q p))
    wire (const none) ((optionSome Q).comp mergePair_poly)
  have both := optionElimWithInput (body := fun (_ : Query) out => some out)
    Ports.Closure.cleanStep_poly reduced ((optionSome Q).comp (snd Q Q))
  exact both.of_enc_eq (fun q => by cases h : cleanStep q <;> cases h' : first q.1 <;> simp [select,h,h'])

theorem step_bits (q : Query) : (Q (step q)).length ≤ (Q q).length := by
  cases h : select q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    rcases select_cases h with fromRow | ⟨r,s,_,rfl⟩
    · exact Ports.Closure.cleanStep_bits fromRow
    · exact mergePair_bits q (r,s)

theorem step_poly : ComputableInPolyTime step Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) (q : Query) => q)
    select_poly id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select q <;> simp [step,h])

theorem core_poly : ComputableInPolyTime core Q Q :=
  iterate_of_bounded_growth ((length_list T).comp (fst F E)) id' step_poly (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits q)

theorem decide_poly : ComputableInPolyTime decide Q (encOption B) :=
  Anchors.decide_poly.comp core_poly

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have run := optionElimWithInput (body := fun (_ : Query) answer => some answer)
    decide_poly Anchors.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : decide q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires
