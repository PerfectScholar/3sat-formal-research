import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotient

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle)
open CommonQuotient (Plan lookup)
open SignedPropagationSubstitution (signedValue)
open SignedSharing (encForm encTriple)

set_option maxHeartbeats 1350000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev E := encPair N N
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev S := UnitGround.encState
private abbrev O := GuardImplicationTable.encOracle
private abbrev A := encPair O V
private abbrev K := encPair N L
private abbrev P := encList K

theorem test_poly :
    ComputableInPolyTime (fun p : Oracle × ((Nat × Nat) × Bool) => test p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair O (encPair E B)) B := by
  let d := snd O (encPair E B)
  let l := d.fst'.fst'.prod (const (encOut := B) true)
  let r := d.fst'.snd'.prod (bool_not.comp d.snd')
  let oracle := fst O (encPair E B)
  exact bool_and' (GuardImplicationTable.precedes_poly.comp (oracle.prod (l.prod r)))
    (GuardImplicationTable.precedes_poly.comp (oracle.prod (r.prod l)))

private theorem min_poly : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
  exact (binary_le.ite (fst N N) (snd N N)).of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,min_eq_right (Nat.le_of_not_ge h)])

theorem least_poly :
    ComputableInPolyTime (fun p : (Oracle × List Nat) × Nat => least p.1.1 p.1.2 p.2) (encPair A N) N := by
  let X := encPair A N
  let c := fst X N
  let y := snd X N
  have ask (b : Bool) := test_poly.comp (c.fst'.fst'.prod ((c.snd'.prod y).prod (const (encOut := B) b)))
  have owned := filterWithInput
    (test := fun (p : (Oracle × List Nat) × Nat) y => test p.1.1 p.2 y false || test p.1.1 p.2 y true)
    (fst A N).snd' (bool_or' (ask false) (ask true))
  exact foldl_of_bounded_growth owned (snd A N) min_poly (growth := 0) (fun seed v => by
    simpa only [Nat.add_zero] using (length_encNat_mono (min_le_left seed v)))

theorem choose_poly :
    ComputableInPolyTime (fun p : (Oracle × List Nat) × Nat => choose p.1.1 p.1.2 p.2) (encPair A N) L := by
  let X := encPair A N
  let p := fst X N
  let y := snd X N
  have orientation := test_poly.comp (p.fst'.fst'.prod ((p.snd'.prod y).prod (const (encOut := B) false)))
  have packed : ComputableInPolyTime (fun p : (Oracle × List Nat) × Nat => (p,least p.1.1 p.1.2 p.2))
      X (encPair X N) := (id' (encIn := X)).prod least_poly
  exact ((y.prod (bool_not.comp orientation)).comp packed).of_enc_eq (fun _ => rfl)

theorem buildPlan_poly : ComputableInPolyTime buildPlan S P := by
  have source : ComputableInPolyTime (fun s : State => (GuardImplicationTable.build s.1,Projected.keys s)) S A :=
    (GuardImplicationTable.build_poly.comp (fst C encForm)).prod Projected.keys_poly
  have collect := mapWithInput (f := fun (p : Oracle × List Nat) x => (x,choose p.1 p.2 x))
    (snd O V) ((snd A N).prod choose_poly)
  exact (collect.comp source).of_enc_eq (fun _ => rfl)

private theorem lookup_poly :
    ComputableInPolyTime (fun p : Plan × Nat => lookup p.1 p.2) (encPair P N) L := by
  let X := encPair P N
  let key := snd P N
  have found := findWithInput (test := fun (p : Plan × Nat) e => e.1 == p.2) (fst P N)
    (beq (snd X K).fst' (fst X K).snd')
  have value := optionMapWithInput (f := fun _ (e : Nat × (Nat × Bool)) => e.2) found ((snd X K).snd')
  exact optionGetDWithInput value (key.prod (const (encOut := B) false))

private theorem rename_poly :
    ComputableInPolyTime (fun p : Plan × Literal Nat => SignedPropagationSubstitution.rename (lookup p.1) p.2) (encPair P L) L := by
  let lit := snd P L
  have rep := lookup_poly.comp ((fst P L).prod lit.fst')
  exact (rep.fst'.prod (rep.snd'.ite (bool_not.comp lit.snd') lit.snd')).of_enc_eq
    (by intro p; simp [SignedPropagationSubstitution.rename,signedValue])

theorem contract_poly :
    ComputableInPolyTime (fun p : Plan × CNF Nat => contract p.1 p.2) (encPair P C) C := by
  have row := mapWith rename_poly (fst P R) (snd P R)
  have all := mapWith row (fst P C) (snd P C)
  have clean := HornPair.clean_poly.comp (filter (bool_not.comp HornPair.tautology_poly))
  exact (clean.comp all).of_enc_eq (fun _ => rfl)

private theorem formula_poly : ComputableInPolyTime formula S C :=
  listAppend' (fst C encForm) (flatMapWithInput (snd C encForm) (Anchors.rowCNF_poly.comp (snd S encTriple)))

theorem reduce_poly : ComputableInPolyTime reduce S C := by
  have input : ComputableInPolyTime (fun s : State => (buildPlan s,formula s)) S (encPair P C) :=
    buildPlan_poly.prod formula_poly
  exact (contract_poly.comp input).of_enc_eq (fun _ => rfl)

theorem decide_poly : ComputableInPolyTime decide S (encOption B) :=
  TwoTerminal.finishBinary_poly.comp reduce_poly

def attempt (q : Query) : Option Bool := decide (UnitGround.prepare q)

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).orElse (fun _ => EqualQuotient.solve limit cap q)

attribute [local irreducible] decide attempt EqualQuotient.solve

theorem attempt_sound {q : Query} {b : Bool} (out : attempt q = some b) :
    b = true ↔ Pinned q := by
  unfold attempt at out
  exact (decide_sound (UnitGround.prepare_width q) out).trans (UnitGround.prepare_exact q)

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases h : attempt q with
  | none => exact EqualQuotient.solve_sound (by simpa [solve,h] using out)
  | some v =>
    have eq : v = b := by simpa [solve,h] using out
    subst b
    exact attempt_sound h

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : EqualQuotient.solve limit cap q = some b) : solve limit cap q = some b := by
  cases h : attempt q with
  | none => simpa [solve,h] using old
  | some v =>
    have same := Bool.eq_iff_iff.mpr ((attempt_sound h).trans (EqualQuotient.solve_sound old).symm)
    simp [solve,h,same]

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery (encOption B) :=
  (optionElimWithInput (body := fun (_ : Query) b => some b)
    (decide_poly.comp UnitGround.prepare_poly) (EqualQuotient.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by
      cases h : decide (UnitGround.prepare q) <;> simp [solve,attempt,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient
