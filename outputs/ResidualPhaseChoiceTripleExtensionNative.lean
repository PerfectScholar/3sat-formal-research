import ResidualPhaseChoiceTripleExtension
import ResidualChoiceTernaryTableNative
import ResidualPhaseChoiceTwoSupportNative
import ResidualScopeConsistencyNative
import ResidualNAEWireNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TripleExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ternary (Boundary Entry)
open SameScopeTrim (Table)
open ScopeConsistency (Tables)
open BinaryAffine (Lit)
open ChoiceHelly (coherent coherent_choices_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev X := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R U
private abbrev G := encList D
private abbrev V := encPair U L
private abbrev K := encPair V V
private abbrev T := encList K
private abbrev S := encPair G T
private abbrev B := encPair D (encPair D D)
private abbrev E := encPair V (encPair V V)
private abbrev A := encPair S X
private abbrev NS := encList N
private abbrev W := encList X
private abbrev Y := encPair NS (encList W)
private abbrev O := encOption X

set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

theorem name_poly : ComputableInPolyTime name V N := by
  let t := snd U L
  have sign : ComputableInPolyTime (fun a : Choice => a.2.2.toNat) V N :=
    (t.snd'.ite (const (encOut := N) 1) (const 0)).of_enc_eq
      (fun a => by cases a.2.2 <;> rfl)
  exact NAE.pair_nat_poly.comp ((unary_to_binary.comp (fst U L)).prod
    (NAE.pair_nat_poly.comp (t.fst'.prod sign)))

theorem scopes_poly : ComputableInPolyTime scopes G (encList B) := by
  let i := encPair G D
  let j := encPair i D
  let f := fst j D
  let p := f.fst'.snd'
  let q := f.snd'
  let r := snd j D
  have good := bool_and' (unary_le' p.snd' q.snd') (unary_le' q.snd' r.snd')
  have rest := filterWithInput (test := fun (p : (List Domain × Domain) × Domain) r =>
    decide (p.1.2.2 ≤ p.2.2) && decide (p.2.2 ≤ r.2)) (fst i D).fst' good
  have tail := mapWithInput (f := fun (p : (List Domain × Domain) × Domain) r => (p.1.2,p.2,r))
    rest (p.prod (q.prod r))
  have middle := flatMapWithInput (f := fun (p : List Domain × Domain) q =>
    (p.1.filter fun r => decide (p.2.2 ≤ q.2) && decide (q.2 ≤ r.2)).map (p.2,q,·))
    (fst G D) tail
  exact flatMapWithInput id' middle

private theorem names_poly : ComputableInPolyTime names B NS := by
  let p := fst D (encPair D D)
  let q := snd D (encPair D D)
  have domains := cons' p (cons' q.fst' (cons' q.snd' (const (encOut := G) [])))
  exact (map name_poly).comp (options_poly.comp domains)

private theorem selected_poly : ComputableInPolyTime (fun p : Entry × Nat => selected p.1 p.2)
    (encPair E N) X := by
  let t := fst E N
  let v := snd E N
  have a := beq v (name_poly.comp t.fst')
  have b := beq v (name_poly.comp t.snd'.fst')
  have c := beq v (name_poly.comp t.snd'.snd')
  exact bool_or' (bool_or' a b) c

private theorem word_poly : ComputableInPolyTime (fun p : List Nat × Entry => word p.1 p.2)
    (encPair NS E) W :=
  mapWithInput (f := fun (p : List Nat × Entry) v => selected p.2 v)
    (fst NS E) (selected_poly.comp ((fst (encPair NS E) N).snd'.prod (snd (encPair NS E) N)))

private theorem internal_poly : ComputableInPolyTime (fun p : Relation × Entry => internal p.1 p.2)
    (encPair T E) X := by
  let rel := fst T E
  let t := snd T E
  have ab := coherent_choices_poly.comp (rel.prod (t.fst'.prod t.snd'.fst'))
  have ac := coherent_choices_poly.comp (rel.prod (t.fst'.prod t.snd'.snd'))
  have bc := coherent_choices_poly.comp (rel.prod (t.snd'.fst'.prod t.snd'.snd'))
  exact bool_and' (bool_and' ab ac) bc

private theorem fitsRow_poly : ComputableInPolyTime (fun p : (Relation × Entry) × Domain =>
    fitsRow p.1.1 p.1.2 p.2) (encPair (encPair T E) D) X := by
  let i := encPair (encPair T E) D
  let f := fst i L
  let rel := f.fst'.fst'
  let t := f.fst'.snd'
  let l := offer_poly.comp (f.snd'.prod (snd i L))
  have a := coherent_choices_poly.comp (rel.prod (l.prod t.fst'))
  have b := coherent_choices_poly.comp (rel.prod (l.prod t.snd'.fst'))
  have c := coherent_choices_poly.comp (rel.prod (l.prod t.snd'.snd'))
  exact anyWithInput (test := fun (p : (Relation × Entry) × Domain) x =>
    coherent p.1.1 (offer p.2 x) p.1.2.1 && coherent p.1.1 (offer p.2 x) p.1.2.2.1 &&
      coherent p.1.1 (offer p.2 x) p.1.2.2.2) (snd (encPair T E) D).fst' (bool_and' (bool_and' a b) c)

theorem keeps_poly : ComputableInPolyTime (fun p : (State × Bool) × Entry => keeps p.1.1 p.1.2 p.2)
    (encPair A E) X := by
  let i := encPair A E
  let args := fst A E
  let rel := args.fst'.snd'.prod (snd A E)
  let inTriple := internal_poly.comp rel
  have outside := allWithInput (test := fun (p : (State × Bool) × Entry) d => fitsRow p.1.1.2 p.2 d)
    args.fst'.fst' (fitsRow_poly.comp ((rel.comp (fst i D)).prod (snd i D)))
  exact bool_and' inTriple (bool_or' (bool_not.comp args.snd') outside)

theorem table_poly : ComputableInPolyTime (fun p : (State × Bool) × Boundary => table p.1.1 p.1.2 p.2)
    (encPair A B) Y := by
  let i := encPair A B
  let ns := names_poly.comp (snd A B)
  let p := fst i E
  have checked := filterWithInput (test := fun (p : (State × Bool) × Boundary) t => keeps p.1.1 p.1.2 t)
    (Ternary.entries_poly.comp (snd A B)) (keeps_poly.comp (p.fst'.prod (snd i E)))
  have words := mapWithInput (f := fun (p : (State × Bool) × Boundary) t => word (names p.2) t)
    checked (word_poly.comp ((ns.comp p).prod (snd i E)))
  exact ns.prod words

theorem tables_poly : ComputableInPolyTime (fun p : State × Bool => tables p.1 p.2) A (encList Y) :=
  mapWithInput (f := fun (p : State × Bool) b => table p.1 p.2 b)
    (scopes_poly.comp (fst S X).fst') table_poly

theorem refutes_poly : ComputableInPolyTime refutes S X := by
  let ts := encList Y
  have isEmpty : ComputableInPolyTime (fun p : Tables × Table => p.2.2.isEmpty) (encPair ts Y) X := by fun_prop
  have rejects : ComputableInPolyTime ScopeConsistency.emptyTable ts X := anyWithInput id' isEmpty
  exact rejects.comp (ScopeConsistency.close_poly.comp (tables_poly.comp (id'.prod (const true))))

theorem follow_poly : ComputableInPolyTime follow S O :=
  refutes_poly.ite (const (some true)) (decideResidual_poly.comp TwoSupport.sweep_poly)

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have check := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact check.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.TripleExtension
