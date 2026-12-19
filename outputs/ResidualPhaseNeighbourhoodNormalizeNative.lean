import ResidualPhaseNeighbourhoodNormalize

namespace CanonicalResidual.PhaseJoin.Neighbourhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encGroup := encPair encPhases encPhases
private abbrev encEntry := encPair encCNF encPhases
private abbrev encTable := encList encEntry

private theorem leftCodes_poly : ComputableInPolyTime leftCodes encGroups encPhases :=
  (AutarkyProfile.dedup_poly encCNF).comp ((flatten encCNF).comp (map (fst encPhases encPhases)))

private theorem rightCodes_poly : ComputableInPolyTime rightCodes encGroups encPhases :=
  (AutarkyProfile.dedup_poly encCNF).comp ((flatten encCNF).comp (map (snd encPhases encPhases)))

theorem collectRights_poly : ComputableInPolyTime (fun p : List Group × CNF Nat => collectRights p.1 p.2)
    (encPair encGroups encCNF) encPhases := by
  let arg := encPair encGroups encCNF
  let ctx := fst arg encGroup
  have test := contains (snd arg encGroup).fst' ctx.snd'
  have kept := filterWithInput (test := fun (p : List Group × CNF Nat) g => g.1.contains p.2)
    (fst encGroups encCNF) test
  exact ((flatten encCNF).comp (map (snd encPhases encPhases))).comp kept

theorem signature_poly : ComputableInPolyTime (fun p : List Group × CNF Nat => signature p.1 p.2)
    (encPair encGroups encCNF) encPhases := by
  let ctx := encPair encPhases encPhases
  let pool := (rightCodes_poly.comp (fst encGroups encCNF)).prod collectRights_poly
  have keep := filterWithInput (test := fun (p : List (CNF Nat) × List (CNF Nat)) r => p.2.contains r)
    (fst encPhases encPhases) (contains (fst ctx encCNF).snd' (snd ctx encCNF))
  exact keep.comp pool

theorem classify_poly : ComputableInPolyTime classify encGroups encTable :=
  mapWithInput (f := fun (gs : List Group) l => (l,signature gs l)) leftCodes_poly
    ((snd encGroups encCNF).prod signature_poly)

theorem groupClassified_poly : ComputableInPolyTime groupClassified encTable encGroups := by
  have empty : ComputableInPolyTime (List.isEmpty (α := CNF Nat)) encPhases encBool := by fun_prop
  have keys := (AutarkyProfile.dedup_poly encPhases).comp
    ((filter (bool_not.comp empty)).comp (map (snd encCNF encPhases)))
  let arg := encPair encTable encPhases
  let ctx := fst arg encEntry
  have test := (snd arg encEntry).snd'.beq ctx.snd'
  have selected := filterWithInput (test := fun (p : Classification × List (CNF Nat)) q => q.2 == p.2)
    (fst encTable encPhases) test
  have fields := ((map (fst encCNF encPhases)).comp selected).prod (snd encTable encPhases)
  exact mapWithInput (f := fun (t : Classification) (s : List (CNF Nat)) =>
    ((t.filter fun (q : CNF Nat × List (CNF Nat)) => q.2 == s).map Prod.fst,s)) keys fields

theorem normalize_poly : ComputableInPolyTime normalize encSplit encSplit :=
  (fst encPairCNF encGroups).prod ((groupClassified_poly.comp classify_poly).comp (snd encPairCNF encGroups))

theorem projectNormalized_poly : ComputableInPolyTime projectNormalized (encPair encSplit encNat) encSplit :=
  normalize_poly.comp projectLeft_poly

end CanonicalResidual.PhaseJoin.Neighbourhood

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.classify_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.projectNormalized_poly
