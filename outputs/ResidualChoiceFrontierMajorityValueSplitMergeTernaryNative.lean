import ResidualChoiceFrontierMajorityValueSplitMergeTernary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encList encNat
private abbrev F := encList N
private abbrev E := encPair encNat encNat
private abbrev P := encPair F E
private abbrev G := encList E

private theorem permitted_poly :
    ComputableInPolyTime (fun p : (Form × Nat × Nat) × Nat =>
      permitted p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair P encNat) encBool := by
  let p := fst P encNat
  let source := p.fst'
  let u := p.snd'.fst'
  let v := p.snd'.snd'
  let w := snd P encNat
  have atTips := bool_or' (beq w u) (beq w v)
  have left := bool_not.comp (contains (starts_poly.comp source) w)
  have right := bool_not.comp (contains (ends_poly.comp source) w)
  have ns := cons' w (cons' u (cons' v (const ([] : List Nat))))
  have safe := bool_not.comp (mandatoryClause_poly.comp (source.prod ns))
  exact bool_or' atTips (bool_and' (bool_and' left right) safe)

theorem eligible_poly :
    ComputableInPolyTime (fun p : Form × Nat × Nat => eligible p.1 p.2.1 p.2.2) P N :=
  filterWithInput (test := fun (p : Form × Nat × Nat) w => permitted p.1 p.2.1 p.2.2 w)
    (names_poly.comp (fst F E)) permitted_poly

theorem pairBad_poly :
    ComputableInPolyTime (fun p : Form × Nat × Nat => pairBad p.1 p.2.1 p.2.2) P encBool := by
  let input := fst F E
  let ends := snd F E
  have pair := cons' ends.fst' (cons' ends.snd' (const ([] : List Nat)))
  have clear := bool_not.comp (mandatoryClause_poly.comp (input.prod pair))
  have graph : ComputableInPolyTime
      (fun p : Form × Nat × Nat => induced (edges p.1) (eligible p.1 p.2.1 p.2.2)) P G :=
    induced_poly.comp ((edges_poly.comp input).prod eligible_poly)
  have ask : ComputableInPolyTime
      (fun p : Edges × Nat × Nat => connected p.1 p.2.1 p.2.2) (encPair G E) encBool :=
    connected_poly
  have reaches := ask.comp (graph.prod ends)
  exact (bool_and' clear reaches).of_enc_eq (fun _ => rfl)

theorem endpoints_poly : ComputableInPolyTime endpoints F (encList E) := by
  have entries := (AutarkyProfile.dedup_poly encNat).comp starts_poly
  have exits := (AutarkyProfile.dedup_poly encNat).comp ends_poly
  let data := fst (encPair F encNat) encNat
  let v := snd (encPair F encNat) encNat
  have pairs := mapWithInput (f := fun (q : Form × Nat) v => (q.2,v))
    (exits.comp (fst F encNat)) (data.snd'.prod v)
  exact flatMapWithInput (f := fun (f : Form) u => (ends f).dedup.map fun v => (u,v))
    entries pairs

theorem findBad_poly : ComputableInPolyTime findBad F (encOption E) :=
  findWithInput (test := fun (f : Form) (p : Nat × Nat) => pairBad f p.1 p.2)
    endpoints_poly pairBad_poly

theorem checkTernary_poly : ComputableInPolyTime checkTernary F (encOption encBool) := by
  have fits : ComputableInPolyTime (fun r : List Nat => decide (r.length ≤ 3)) N encBool :=
    unary_le' (length_list encNat) (const 3)
  have width := allWithInput (test := fun (_ : Form) r => decide (r.length ≤ 3))
    (id' (encIn := F)) (fits.comp (snd F N))
  have miss : ComputableInPolyTime (fun x : Option (Nat × Nat) => x.isNone) (encOption E) encBool :=
    (beq (id' (encIn := encOption E)) (const none)).of_enc_eq (fun x => by cases x <;> rfl)
  exact width.ite ((optionSome encBool).comp (miss.comp findBad_poly)) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing
