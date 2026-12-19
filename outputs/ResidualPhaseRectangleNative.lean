import ResidualPhaseRectangle

/-! Discover possible cuts inside the explicit co-occurrence graph and test their phase products. -/
namespace CanonicalResidual.PhaseJoin.Rectangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encNames := encList encNat
abbrev encCut := encPair encFactor encNames
abbrev encParts := encPair encFactor encFactor
private abbrev encPhases := encList encCNF
private abbrev encPairCNF := encPair encCNF encCNF
private abbrev encPairs := encList encPairCNF

theorem rows_poly : ComputableInPolyTime rows encFactor encCNF :=
  listAppend' (fst encCNF encPhases) ((flatten BatchBinary.encRow).comp (snd encCNF encPhases))

theorem scope_poly : ComputableInPolyTime scope encFactor encNames :=
  (CNF.computableInPolyTime_distinctVars encNat).comp rows_poly

theorem slice_poly : ComputableInPolyTime (fun q : CNF Nat × List Nat => slice q.2 q.1)
    (encPair encCNF encNames) encPairCNF := TwoTerminal.localRows_poly.prod TwoTerminal.outsideRows_poly

theorem pairs_poly : ComputableInPolyTime pairs encCut encPairs :=
  mapWithInput (f := fun (p : Cut) f => slice p.2 f) (fst encFactor encNames).snd'
    (slice_poly.comp ((snd encCut encCNF).prod (fst encCut encCNF).snd'))

theorem isRectangle_poly : ComputableInPolyTime isRectangle encPairs encBool := by
  let ctx := encPair encPairs encPairCNF
  let within := fst ctx encPairCNF
  let q := snd ctx encPairCNF
  have containsProduct := contains within.fst' (within.snd'.fst'.prod q.snd')
  have forP : ComputableInPolyTime (fun p : List Pair × Pair => p.1.all fun q => p.1.contains (p.2.1,q.2))
      ctx encBool := allWithInput (test := fun (p : List Pair × Pair) q => p.1.contains (p.2.1,q.2))
    (fst encPairs encPairCNF) containsProduct
  exact allWithInput (test := fun (ps : List Pair) p => ps.all fun q => ps.contains (p.1,q.2)) id' forP

theorem parts_poly : ComputableInPolyTime parts encCut encParts := by
  let original := (fst encFactor encNames).fst'
  let b := snd encFactor encNames
  have header := slice_poly.comp (original.prod b)
  have left := (AutarkyProfile.dedup_poly encCNF).comp ((map (fst encCNF encCNF)).comp pairs_poly)
  have right := (AutarkyProfile.dedup_poly encCNF).comp ((map (snd encCNF encCNF)).comp pairs_poly)
  exact (header.fst'.prod left).prod (header.snd'.prod right)

set_option maxHeartbeats 950000 in
theorem admissible_poly : ComputableInPolyTime admissible encCut encBool := by
  have len := (length_list encNat).comp scope_poly
  let l := len.comp parts_poly.fst'
  let r := len.comp parts_poly.snd'
  let initial := len.comp (fst encFactor encNames)
  exact bool_and' (isRectangle_poly.comp pairs_poly)
    (bool_and' (bool_and' (unary_lt' (const 0) l) (unary_lt' (const 0) r)) (unary_le' (unary_add' l r) initial))

def candidate (p : Factor × Nat) : List Nat :=
  Cofactor.Blocks.reach (scope p.1).length (rows p.1,scope p.1) p.2

set_option maxHeartbeats 800000 in
theorem candidate_poly : ComputableInPolyTime candidate (encPair encFactor encNat) encNames := by
  let f := fst encFactor encNat
  let q := (rows_poly.comp f).prod (scope_poly.comp f)
  let fuel := (length_list encNat).comp (scope_poly.comp f)
  let seed := cons' (snd encFactor encNat) (const [])
  have activeSize := (Cofactor.Blocks.active_poly.comp q).polyBounded_length
  have limit := seed.polyBounded_length.add activeSize
  let inv (p : Factor × Nat) (_ : Nat) (vs : List Nat) :=
    (encNames vs).length ≤ (encNames [p.2]).length +
      (encNames (Cofactor.Blocks.active (rows p.1,scope p.1))).length
  exact (iterateWith_spec (step := Cofactor.Blocks.grow) q fuel seed Cofactor.Blocks.grow_poly inv
    (fun _ => Nat.le_add_right ..) (fun p _ vs _ _ =>
      (length_encList_sublist encNat (List.filter_sublist (l := Cofactor.Blocks.active (rows p.1,scope p.1)))).trans
        (Nat.le_add_left ..)) limit (fun _ _ _ _ h => h)).1

def choose (f : Factor) : Option (List Nat) :=
  ((scope f).map fun v => candidate (f,v)).find? fun b => admissible (f,b)

theorem choose_poly : ComputableInPolyTime choose encFactor (encOption encNames) :=
  findWithInput (test := fun (f : Factor) b => admissible (f,b)) (mapWithInput scope_poly candidate_poly) admissible_poly

def children (f : Factor) : Network := (choose f).elim [f] (fun b =>
  let p := parts (f,b)
  [p.1,p.2])

theorem children_poly : ComputableInPolyTime children encFactor encNetwork := by
  have keep : ComputableInPolyTime (fun f : Factor => [f]) encFactor encNetwork := cons' id' (const [])
  have expand : ComputableInPolyTime (fun p : Cut => [(parts p).1,(parts p).2]) encCut encNetwork :=
    cons' parts_poly.fst' (cons' parts_poly.snd' (const []))
  exact optionElimWithInput (body := fun f b => [(parts (f,b)).1,(parts (f,b)).2]) choose_poly keep expand

def round (net : Network) : Network := net.flatMap children

theorem round_poly : ComputableInPolyTime round encNetwork encNetwork :=
  flatMapWithInput (f := fun (_ : Network) f => children f) id' (children_poly.comp (snd encNetwork encFactor))

end CanonicalResidual.PhaseJoin.Rectangle

#print axioms CanonicalResidual.PhaseJoin.Rectangle.candidate_poly
#print axioms CanonicalResidual.PhaseJoin.Rectangle.round_poly
