import ResidualChoiceFrontierMajorityValueSplitSignedSharingNative
import ResidualChoiceFrontierMajorityValueSplitSignedSharingReduction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem port_poly : ComputableInPolyTime port L encNat := by
  let key := binary_mul' (const 2) (fst encNat encBool)
  let label := (snd encNat encBool).ite (const (encOut := encNat) 3) (const 4)
  exact binary_add' key label

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem clauseRow_poly : ComputableInPolyTime clauseRow R encTriple := by
  have first := listGetDWithInput (id' (encIn := R)) (const 0) (0,true)
  have middle := listGetDWithInput (id' (encIn := R)) (const 1) (0,true)
  have last := listGetDWithInput (id' (encIn := R)) (const 2) (0,true)
  have flipPort := port_poly.comp flip_poly
  exact (port_poly.comp first).prod ((flipPort.comp middle).prod (flipPort.comp last))

private theorem nameRows_poly : ComputableInPolyTime nameRows encNat encForm := by
  let q := id' (encIn := encNat)
  let p := port_poly.comp (q.prod (const true))
  let n := port_poly.comp (q.prod (const false))
  let lo := const (encIn := encNat) (encOut := encNat) 0
  let hi := const (encIn := encNat) (encOut := encNat) 1
  let ends := lo.prod hi
  let copies := p.prod n
  exact cons' (p.prod ends) (cons' (n.prod ends) (cons' (lo.prod copies)
    (cons' (hi.prod copies) (const ([] : Form)))))

private theorem plant_names_poly :
    ComputableInPolyTime (fun f : CNF Nat => f.vars.dedup.flatMap nameRows) encCNF encForm := by
  let names := (AutarkyProfile.dedup_poly encNat).comp (CNF.computableInPolyTime_vars encNat)
  exact flatMapWithInput (f := fun (_ : CNF Nat) x => nameRows x) names
    (nameRows_poly.comp (snd encCNF encNat))

theorem plant_poly : ComputableInPolyTime plant encCNF encForm :=
  listAppend' (listAppend' (const sentinel) plant_names_poly) (map clauseRow_poly)

theorem translate_poly : ComputableInPolyTime translate encCNF encForm :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite plant_poly (const [])

def Nonfaithful : Set Form := {f | ¬ Faithful f}

theorem sharing_reduction : PolyTimeReducible encCNF encForm NAEEUThreeSAT Nonfaithful :=
  ⟨translate,translate_poly,fun f => (translate_nonfaithful f).symm⟩

theorem nonfaithful_npHard : NPHard encForm Nonfaithful :=
  NAEEUThreeSAT_npComplete.2.trans sharing_reduction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing
