import ResidualColourPairQuotient
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ColourApexFold.PairQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair Ns Es
private abbrev Q := encPair H E
private abbrev S := encOption H
private abbrev O := encOption encBool
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C

set_option maxHeartbeats 1150000

private theorem pool_row_poly : ComputableInPolyTime (fun p : List Nat × Nat =>
    (p.1.filter fun y => p.2 ≤ y).map (p.2,·)) (encPair Ns N) Es := by
  let x := fst (encPair Ns N) N
  let y := snd (encPair Ns N) N
  have allowed := filterWithInput (test := fun (p : List Nat × Nat) y => p.2 ≤ y)
    (fst Ns N) (binary_le' x.snd' y)
  exact mapWithInput (f := fun (p : List Nat × Nat) y => (p.2,y)) allowed (x.snd'.prod y)

theorem pool_poly : ComputableInPolyTime pool Ns Es := by
  change ComputableInPolyTime (fun vs : List Nat =>
    vs.flatMap fun u => (vs.filter fun y => Decidable.decide (u ≤ y)).map (u,·)) Ns Es
  exact flatMapWithInput (f := fun (vs : List Nat) (u : Nat) =>
    (vs.filter fun y => Decidable.decide (u ≤ y)).map (u,·)) (id' (encIn := Ns)) pool_row_poly

theorem normalize_poly : ComputableInPolyTime normalize H H := by
  let vertices := fst Ns Es
  have check := filterWithInput (test := fun (g : Graph) e => adjacent g e.1 e.2)
    (pool_poly.comp vertices) adjacent_poly
  exact vertices.prod check

theorem candidates_poly : ComputableInPolyTime candidates H Es := by
  let e := snd H E
  have ahead := binary_lt' e.fst' e.snd'
  have test := bool_and' ahead (bool_not.comp adjacent_poly)
  exact filterWithInput (test := fun (g : Graph) e => missing g e) (pool_poly.comp (fst Ns Es)) test

theorem add_edge_poly : ComputableInPolyTime (fun p : Graph × Edge => addEdge p.1 p.2) Q H := by
  let g := fst H E
  exact g.fst'.prod (cons' (snd H E) g.snd')

private theorem rename_poly : ComputableInPolyTime (fun p : Edge × Nat => rename p.1 p.2) (encPair E N) N := by
  let e := fst E N
  let x := snd E N
  exact (beq x e.snd').ite e.fst' x

theorem identify_poly : ComputableInPolyTime (fun p : Graph × Edge => identify p.1 p.2) Q H := by
  let g := fst H E
  let x := fst Q N
  let v := snd Q N
  have keep := bool_not.comp (beq v x.snd'.snd')
  have names := filterWithInput (test := fun (p : Graph × Edge) v => v != p.2.2) g.fst' keep
  let p := fst Q E
  let e := snd Q E
  let endpoints := (rename_poly.comp (p.snd'.prod e.fst')).prod (rename_poly.comp (p.snd'.prod e.snd'))
  have edges := mapWithInput (f := fun (p : Graph × Edge) (e : Edge) => (rename p.2 e.1,rename p.2 e.2))
    g.snd' endpoints
  exact names.prod edges

theorem dead_poly : ComputableInPolyTime dead H encBool := by
  let g := fst H N
  let v := snd H N
  have self := anyWithInput (test := fun (g : Graph) u => adjacent g u u) (fst Ns Es)
    (adjacent_poly.comp (g.prod (v.prod v)))
  exact bool_or' self ApexLift.rejects_poly

theorem probe_poly : ComputableInPolyTime (fun p : Graph × Edge => probe p.1 p.2) Q (encOption S) := by
  let T := encPair H H
  let different := fst H H
  let same := snd H H
  let noDifferent := dead_poly.comp different
  let noSame := dead_poly.comp same
  let rememberDifferent := (optionSome S).comp ((optionSome H).comp (normalize_poly.comp different))
  let rememberSame := (optionSome S).comp ((optionSome H).comp (normalize_poly.comp same))
  have decide := noDifferent.ite (noSame.ite (const (encIn := T) (encOut := encOption S) (some none)) rememberSame)
    (noSame.ite rememberDifferent (const (encOut := encOption S) none))
  exact (decide.comp (add_edge_poly.prod identify_poly)).of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime step H S := by
  have scanned := findSome_poly (offer := probe) candidates_poly probe_poly
  have stable := optionSome H
  exact dead_poly.ite (const (encOut := S) none) (optionGetDWithInput scanned stable)

theorem advance_poly : ComputableInPolyTime advance S S := by
  have res := optionMapWithInput (f := fun (_ : Option Graph) g => step g) (id' (encIn := S))
    (step_poly.comp (snd S H))
  exact (optionGetDWithInput res (const (encOut := S) none)).of_enc_eq
    (fun p => by cases p <;> rfl)

theorem fuel_poly : ComputableInPolyTime fuel H U := by
  have n := (length_list N).comp (fst Ns Es)
  exact unary_add' (unary_add' (const (encOut := U) 1) n) (unary_mul' n n)

private theorem size_within (original : Graph) (st : Option Graph) (inside : Within original st) :
    (S st).length ≤ (S (some (original.1,pool original.1))).length := by
  cases st with
  | none => simp [encOption_none,encOption_some]
  | some g =>
    obtain ⟨names,edges⟩ := inside g rfl
    have a := length_encList_sublist N names
    have b := length_encList_sublist E edges
    change (Ns g.1).length ≤ (Ns original.1).length at a
    change (Es g.2).length ≤ (Es (pool original.1)).length at b
    simp only [encOption_some,List.length_cons,length_encPair]
    omega

theorem run_poly : ComputableInPolyTime run H S := by
  have init := (optionSome H).comp normalize_poly
  have cap := (optionSome H).comp ((fst Ns Es).prod (pool_poly.comp (fst Ns Es)))
  have tick : ComputableInPolyTime (fun p : Graph × Option Graph => advance p.2) (encPair H S) S :=
    advance_poly.comp (snd H S)
  exact (iterateWith_spec (step := fun _ st => advance st) (id' (encIn := H)) fuel_poly init tick
    (fun g _ s => Within g s) initial_within (fun _ _ _ _ h => advance_within h)
    (size := fun g => (S (some (g.1,pool g.1))).length) cap.polyBounded_length
    (fun g _ st _ h => size_within g st h)).1

theorem rejects_poly : ComputableInPolyTime rejects H encBool := by
  have result := optionElimWithInput (body := fun (_ : Graph) (_ : Graph) => false) run_poly
    (const (encOut := encBool) true) (const (encOut := encBool) false)
  exact result.of_enc_eq (fun g => by unfold rejects; cases run g <;> rfl)

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  have test := rejects_poly.comp (snd M H)
  have result := test.ite (const (encOut := O) (some false)) (const none)
  have res := optionMapWithInput (f := fun (_ : Mixed) g => if rejects g then some false else none) read_graph_poly result
  exact (optionGetDWithInput res (const (encOut := O) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [attempt,h])

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly.comp Raw.decode_poly))
    (ApexLift.solve_cnf_poly rank cap held width)

end CanonicalResidual.ColourApexFold.PairQuotient
