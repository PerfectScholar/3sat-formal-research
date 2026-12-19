import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAlias
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusClosureNative
import ResidualHornPairNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open SignedPropagationSubstitution (signedValue)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev J := encPair N L
private abbrev Js := encList J
private abbrev R := encList L
private abbrev P := encList R
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Rep := encPair Ns (encPair P P)
private abbrev Reps := encList Rep
private abbrev E := encPair C Reps
private abbrev M := encPair XORSAT.encoding C
private abbrev O := encOption B
private abbrev OJ := encOption J

set_option maxHeartbeats 1850000

private theorem equation_poly : ComputableInPolyTime equation J C := by
  let u := fst N L
  let v := (snd N L).fst'
  let flip := (snd N L).snd'
  let live := cons' (u.prod (const (encOut := B) true)) (cons' (v.prod flip) (const []))
  let dead := cons' (u.prod (const (encOut := B) false)) (cons' (v.prod (bool_not.comp flip)) (const []))
  exact (cons' dead (cons' live (const []))).of_enc_eq (fun _ => rfl)

private theorem condition_poly : ComputableInPolyTime
    (fun p : CNF Nat × Pins => condition p.1 p.2) (encPair C R) C := by
  have unit : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  exact listAppend' (fst C R) ((map unit).comp (snd C R))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem pairs_poly : ComputableInPolyTime pairs Ns Js := by
  have two : ComputableInPolyTime (fun p : Nat × Nat => [(p.1,p.2,false),(p.1,p.2,true)])
      (encPair N N) Js := by
    let u := fst N N
    let v := snd N N
    exact cons' (u.prod (v.prod (const false))) (cons' (u.prod (v.prod (const true))) (const []))
  let input := encPair Ns N
  let source := fst input N
  let v := snd input N
  let lt := binary_lt' v source.snd'
  have smaller : ComputableInPolyTime (fun p : Names × Nat => p.1.filter (· < p.2)) input Ns :=
    filterWithInput (test := fun (p : Names × Nat) v => Decidable.decide (v < p.2))
      (fst Ns N) lt
  have emit : ComputableInPolyTime
      (fun p : (Names × Nat) × Nat => [(p.1.2,p.2,false),(p.1.2,p.2,true)]) (encPair input N) Js :=
    (two.comp (source.snd'.prod v)).of_enc_eq (fun _ => rfl)
  have go : ComputableInPolyTime (fun p : Names × Nat => (p.1.filter (· < p.2)).flatMap fun v =>
      [(p.2,v,false),(p.2,v,true)]) input Js :=
    flatMapWithInput (f := fun (p : Names × Nat) v => [(p.2,v,false),(p.2,v,true)]) smaller emit
  exact (flatMapWithInput (f := fun (ns : Names) u =>
    (ns.filter (· < u)).flatMap fun v => [(u,v,false),(u,v,true)]) id' go).of_enc_eq (fun _ => rfl)

private theorem reads_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Link × Pins => reads p.1 p.2 bit) (encPair J R) B := by
  let link := fst J R
  let pins := snd J R
  let flip := link.snd'.snd'
  let sign := flip.ite (const (encOut := B) (!bit)) (const (encOut := B) bit)
  exact bool_and' (contains pins (link.fst'.prod sign))
    (contains pins (link.snd'.fst'.prod (const bit)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem direct_poly :
    ComputableInPolyTime (fun p : Link × Report => direct p.1 p.2) (encPair J Rep) B := by
  let A := encPair J Rep
  have pack : ComputableInPolyTime (fun p : (Link × Report) × Pins => (p.1.1,p.2))
      (encPair A R) (encPair J R) := (fst A R).fst'.prod (snd A R)
  let accepted := (snd J Rep).snd'.snd'
  exact allWithInput (test := fun (p : Link × Report) r => reads p.1 r false || reads p.1 r true)
    accepted (bool_or' ((reads_poly false).comp pack) ((reads_poly true).comp pack))

private theorem entails_poly : ComputableInPolyTime (fun p : CNF Nat × Link => entails p.1 p.2)
    (encPair C J) B :=
  JointPivot.implies_poly.comp ((fst C J).prod (equation_poly.comp (snd C J)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem branch_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Link) × Report => p.2.2.2.all (fun r => entails (condition p.1.1 r) p.1.2))
      (encPair (encPair C J) Rep) B := by
  let A := encPair (encPair C J) Rep
  let root := fst A R
  let phase := snd A R
  have conditioned : ComputableInPolyTime (fun p : ((CNF Nat × Link) × Report) × Pins =>
      condition p.1.1.1 p.2) (encPair A R) C :=
    condition_poly.comp (root.fst'.fst'.prod phase)
  have work : ComputableInPolyTime (fun p : ((CNF Nat × Link) × Report) × Pins =>
      entails (condition p.1.1.1 p.2) p.1.1.2) (encPair A R) B :=
    entails_poly.comp (conditioned.prod root.fst'.snd')
  exact allWithInput (test := fun (p : (CNF Nat × Link) × Report) r => entails (condition p.1.1 r) p.1.2)
    (snd (encPair C J) Rep).snd'.snd' work

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem conditional_poly : ComputableInPolyTime (fun p : Batch × Link => conditional p.1 p.2)
    (encPair E J) B := by
  let A := encPair E J
  have pack : ComputableInPolyTime (fun p : Batch × Link => (p.1.1,p.2)) A (encPair C J) :=
    (fst E J).fst'.prod (snd E J)
  let base := entails_poly.comp pack
  let root := fst A Rep
  have full : ComputableInPolyTime (fun p : (Batch × Link) × Report => ((p.1.1.1,p.1.2),p.2))
      (encPair A Rep) (encPair (encPair C J) Rep) := (pack.comp root).prod (snd A Rep)
  let search := anyWithInput (test := fun (p : Batch × Link) r =>
      r.2.2.all (fun ps => entails (condition p.1.1 ps) p.2)) (fst E J).snd' (branch_poly.comp full)
  exact (bool_or' base search).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem seen_poly : ComputableInPolyTime (fun p : Batch × Link => seenDirect p.1 p.2)
    (encPair E J) B := by
  let A := encPair E J
  have pack : ComputableInPolyTime (fun p : (Batch × Link) × Report => (p.1.2,p.2))
    (encPair A Rep) (encPair J Rep) := (fst A Rep).snd'.prod (snd A Rep)
  exact anyWithInput (test := fun (p : Batch × Link) r => direct p.2 r) (fst E J).snd'
    (direct_poly.comp pack)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem find_poly : ComputableInPolyTime find E OJ := by
  have locals : ComputableInPolyTime localPairs E Js := by
    have body : ComputableInPolyTime (fun p : Batch × Report => pairs p.2.1)
        (encPair E Rep) Js := (pairs_poly.comp (snd E Rep).fst').of_enc_eq (fun _ => rfl)
    exact flatMapWithInput (f := fun (_ : Batch) r => pairs r.1) (snd C Reps)
      body
  have global : ComputableInPolyTime (fun p : Batch => pairs (Closure.names p).dedup) E Js :=
    pairs_poly.comp ((AutarkyProfile.dedup_poly N).comp Closure.names_poly)
  let direct := findWithInput (test := fun p r => seenDirect p r) locals seen_poly
  let fallback := findWithInput (test := fun p r => conditional p r) global conditional_poly
  let emit := (optionSome J).comp (snd E J)
  refine (optionElimWithInput (body := fun (_ : Batch) p => some p) direct fallback emit).of_enc_eq ?_
  intro p
  unfold find
  cases (localPairs p).find? (seenDirect p) <;> rfl

private theorem substitution_poly : ComputableInPolyTime (fun p : Link × Nat => substitution p.1 p.2)
    (encPair J N) L := by
  let link := fst J N
  let v := snd J N
  exact ((v.beq link.fst').ite link.snd' (v.prod (const false))).of_enc_eq
    (fun _ => by simp only [beq_iff_eq,substitution])

private theorem rename_poly : ComputableInPolyTime
    (fun p : Link × Literal Nat => SignedPropagationSubstitution.rename (substitution p.1) p.2)
      (encPair J L) L := by
  let literal := snd J L
  let rename := substitution_poly.comp ((fst J L).prod literal.fst')
  let input := fst (encPair J L) L
  let mapped := snd (encPair J L) L
  let newSign := mapped.snd'.ite (bool_not.comp input.snd'.snd') input.snd'.snd'
  exact (mapped.fst'.prod newSign).comp ((id' (encIn := encPair J L)).prod rename)

private theorem mapping_poly : ComputableInPolyTime
    (fun p : Link × Pins => p.2.map (SignedPropagationSubstitution.rename (substitution p.1)))
      (encPair J R) R :=
  mapWithInput (f := fun (p : Link × Pins) l => SignedPropagationSubstitution.rename (substitution p.1) l)
    (snd J R) (rename_poly.comp ((fst (encPair J R) L).fst'.prod (snd (encPair J R) L)))

private theorem rewrite_poly : ComputableInPolyTime
    (fun p : Link × CNF Nat => SignedPropagationSubstitution.rewrite (substitution p.1) p.2)
      (encPair J C) C := by
  let renameRows := mapWithInput
    (f := fun (p : Link × CNF Nat) r => r.map (SignedPropagationSubstitution.rename (substitution p.1)))
    (snd J C) (mapping_poly.comp ((fst (encPair J C) R).fst'.prod (snd (encPair J C) R)))
  exact (filter (bool_not.comp HornPair.tautology_poly)).comp renameRows

private theorem rewrite_names_poly : ComputableInPolyTime
    (fun p : Link × Names => p.2.map fun v => (substitution p.1 v).1) (encPair J Ns) Ns :=
  mapWithInput (f := fun (p : Link × Names) v => (substitution p.1 v).1) (snd J Ns)
    (substitution_poly.fst'.comp ((fst (encPair J Ns) N).fst'.prod (snd (encPair J Ns) N)))

private theorem rewrite_phases_poly : ComputableInPolyTime
    (fun p : Link × Phases => p.2.map (List.map (SignedPropagationSubstitution.rename (substitution p.1))))
      (encPair J P) P :=
  mapWithInput (f := fun (p : Link × Phases) r => r.map (SignedPropagationSubstitution.rename (substitution p.1)))
    (snd J P) (mapping_poly.comp ((fst (encPair J P) R).fst'.prod (snd (encPair J P) R)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem transform_poly : ComputableInPolyTime (fun p : (CNF Nat × Link) × Report =>
    transform p.1.1 p.1.2 p.2) (encPair (encPair C J) Rep) Rep := by
  let A := encPair (encPair C J) Rep
  let root := fst (encPair C J) Rep
  let report := snd (encPair C J) Rep
  have conditioned : ComputableInPolyTime (fun p : (CNF Nat × Link) × Report =>
      restricted p.1.1 p.1.2) A C :=
    listAppend' root.fst' (equation_poly.comp root.snd')
  have restrictQuery : ComputableInPolyTime (fun p : ((CNF Nat × Link) × Report) × Pins =>
      (restricted p.1.1.1 p.1.1.2,p.2)) (encPair A R) (encPair C R) :=
    (conditioned.comp (fst A R)).prod (snd A R)
  have feasible : ComputableInPolyTime (fun p : (CNF Nat × Link) × Report =>
      p.2.2.1.filter (ProjectedPins.viable (restricted p.1.1 p.1.2))) A P :=
    filterWithInput (test := fun (p : (CNF Nat × Link) × Report) r =>
      ProjectedPins.viable (restricted p.1.1 p.1.2) r) report.snd'.fst' (ProjectedPins.viable_poly.comp restrictQuery)
  let Q := encPair A P
  let input := fst A P
  let rows := snd A P
  let link := root.snd'.comp input
  let accepted := (report.snd'.snd').comp input
  have yes : ComputableInPolyTime (fun p : ((CNF Nat × Link) × Report) × Phases =>
      p.2.filter (p.1.2.2.2.contains)) Q P :=
    filterWithInput (test := fun (p : ((CNF Nat × Link) × Report) × Phases) r => p.1.2.2.2.contains r)
      rows (contains (accepted.comp (fst Q R)) (snd Q R))
  let names := rewrite_names_poly.comp (link.prod (report.fst'.comp input))
  let proj := rewrite_phases_poly.comp (link.prod rows)
  let ok := rewrite_phases_poly.comp (link.prod yes)
  exact ((names.prod (proj.prod ok)).comp ((id' (encIn := A)).prod feasible)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem merge_poly : ComputableInPolyTime (fun p : Batch × Link => merge p.1 p.2) (encPair E J) E := by
  let A := encPair E J
  let batch := fst E J
  let link := snd E J
  have args : ComputableInPolyTime (fun p : Batch × Link => (p.1.1,p.2)) A (encPair C J) :=
    batch.fst'.prod link
  have job : ComputableInPolyTime (fun p : (Batch × Link) × Report => ((p.1.1.1,p.1.2),p.2))
      (encPair A Rep) (encPair (encPair C J) Rep) := (args.comp (fst A Rep)).prod (snd A Rep)
  let out := mapWithInput (f := fun (p : Batch × Link) r => transform p.1.1 p.2 r)
    batch.snd' (transform_poly.comp job)
  exact (rewrite_poly.comp (link.prod batch.fst')).prod out

theorem with_alias_poly (held width : Nat) : ComputableInPolyTime (withAlias held width) E O := by
  let work := (Tables.decide_poly held width).comp merge_poly
  refine (optionElimWithInput (body := fun (b : Batch) p => Tables.decide held width (merge b p))
    find_poly (const none) work).of_enc_eq ?_
  intro b
  unfold withAlias
  cases find b <;> rfl

theorem at_closure_poly (held width : Nat) : ComputableInPolyTime (atClosure held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width) (with_alias_poly held width)

theorem after_poly (held width : Nat) : ComputableInPolyTime (afterFirst held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((at_closure_poly held width).comp Closure.close_poly)

theorem decide_poly (held width : Nat) : ComputableInPolyTime (decide held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((after_poly held width).comp Consensus.compact_poly)

theorem attempt_poly (k cap held width : Nat) : ComputableInPolyTime (attempt k cap held width) M O := by
  refine (optionElimWithInput (body := fun (_ : Mixed) batch => decide held width batch)
    (Tables.collect_poly k cap) (const none) ((decide_poly held width).comp (snd M E))).of_enc_eq ?_
  intro s
  unfold attempt
  cases collect k cap s <;> rfl

theorem solve_mixed_poly (k cap held width : Nat) : ComputableInPolyTime (solveMixed k cap held width) M O :=
  BinaryTorsoPath.Mixed.orElse_poly (AffineRelativeBasis.solveRank_poly k)
    (attempt_poly k cap held width)

theorem solve_cnf_poly (k cap held width : Nat) : ComputableInPolyTime (solveCNF k cap held width) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) s => solveMixed k cap held width s)
    Affine.compile_poly (const none) ((solve_mixed_poly k cap held width).comp (snd C M))).of_enc_eq ?_
  intro f
  unfold solveCNF
  cases Affine.compile f <;> rfl

theorem from_sat_poly (k phases held width cap oldCap : Nat) :
    ComputableInPolyTime (fromSAT k phases held width cap oldCap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly (Horn.from_sat_poly cap oldCap)
    (solve_cnf_poly k phases held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias

