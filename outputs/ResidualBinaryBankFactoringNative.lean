import ResidualBinaryBankFactoring

namespace CanonicalResidual.BinaryBankHull.Factoring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1040000
set_option maxRecDepth 11000

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
abbrev encBanks := encList C
abbrev encOutput := encPair C encBanks
private abbrev P := encPair C C
private abbrev Tab := encList P
private abbrev Doc := encPair C Tab

private theorem consequences_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => consequences p.1 p.2) P C := by
  let i := encPair P R
  have treated := cons' (snd P R) (const (encOut := C) [])
  have test := JointPivot.implies_poly.comp ((fst P R).snd'.prod treated)
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => JointPivot.implies (p.2,[r])) (fst C C) test

theorem table_poly : ComputableInPolyTime
    (fun p : CNF Nat × Banks => table p.1 p.2) encOutput Tab := by
  let input := encPair encOutput C
  let f := snd encOutput C
  let pool := (fst encOutput C).fst'
  have attach := f.prod (consequences_poly.comp (pool.prod f))
  exact mapWithInput (f := fun (p : CNF Nat × Banks) f => (f,consequences p.1 f)) (snd C encBanks) attach

private theorem common_poly : ComputableInPolyTime (fun p : CNF Nat × Chart => common p.1 p.2) Doc C := by
  let query := encPair Doc R
  let testAt := encPair query P
  let selected := (snd query P).snd'
  let needle := (fst query P).snd'
  have test := allWithInput
    (test := fun p : (CNF Nat × Chart) × Clause Nat => fun row : CNF Nat × CNF Nat => row.2.contains p.2)
    (fst Doc R).snd' (contains selected needle)
  exact filterWithInput (test := fun (p : CNF Nat × Chart) r => p.2.all fun row => row.2.contains r)
    (fst C Tab) test

private theorem unary_poly : ComputableInPolyTime unary C C := by
  unfold unary
  have small : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => decide (p.2.length ≤ 1)) (encPair C R) B :=
    unary_le' ((length_list L).comp (snd C R)) (const 1)
  exact filterWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 1)) id' small

private theorem passes_poly : ComputableInPolyTime (fun p : CNF Nat × Chart => passes p.1 p.2) Doc B := by
  let p := fst Doc P
  let view := snd Doc P
  have conditioned := listAppend' p.fst' (unary_poly.comp view.snd')
  exact allWithInput (test := fun (p : CNF Nat × Chart) (q : CNF Nat × CNF Nat) => JointPivot.implies (p.1 ++ unary q.2,q.1))
    (snd C Tab) (JointPivot.implies_poly.comp (conditioned.prod view.fst'))

attribute [local irreducible] passes common table in
theorem factor_poly : ComputableInPolyTime factor encBanks (encOption encOutput) := by
  have attach : ComputableInPolyTime
      (fun p : CNF Nat × Banks => (p.1,table p.1 p.2)) encOutput Doc :=
    (fst C encBanks).prod table_poly
  have share : ComputableInPolyTime (fun p : CNF Nat × Chart => (common p.1 p.2,p.2)) Doc Doc :=
    common_poly.prod (snd C Tab)
  have prepared := share.comp (attach.comp (catalogue_poly.prod (id' (encIn := encBanks))))
  have output := (fst C Tab).prod ((map (unary_poly.comp (snd C C))).comp (snd C Tab))
  have finish := passes_poly.ite ((optionSome encOutput).comp output) (const none)
  have binary : ComputableInPolyTime (fun fs : Banks => fs.all (widthOK 2)) encBanks B := allWithInput (test := fun (_ : Banks) f => widthOK 2 f) id'
    ((computableInPolyTime_all_length_le 2).comp (snd encBanks C))
  unfold factor
  exact binary.ite (finish.comp prepared) (const none)

end CanonicalResidual.BinaryBankHull.Factoring
