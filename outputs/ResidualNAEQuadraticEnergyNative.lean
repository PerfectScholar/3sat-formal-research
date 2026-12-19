import ResidualNAEQuadraticEnergy

namespace CanonicalResidual.NAE.QuadraticStar

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000

abbrev encKey := encPair encNat encNat
abbrev encOccurrence := encPair encKey encBool
abbrev encCoupling := encPair encKey encIntBin
abbrev encEnergy := encPair encIntBin (encList encCoupling)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ks := encList encKey
private abbrev Os := encList encOccurrence
private abbrev Ws := encList encCoupling

private theorem pair_poly : ComputableInPolyTime (fun p : Literal Nat × Literal Nat => pair p.1 p.2)
    (encPair L L) encOccurrence := by
  let a := fst L L
  let b := snd L L
  let u := a.fst'
  let v := b.fst'
  have sorted := (binary_le.comp (u.prod v)).ite_decide (u.prod v) (v.prod u)
  exact sorted.prod (beq a.snd' b.snd')

private theorem rowPairs_poly : ComputableInPolyTime rowPairs R Os := by
  let read (i : Nat) := listGetDWithInput (id' (encIn := R)) (const (encOut := U) i) ((0,false) : Literal Nat)
  let lr := pair_poly.comp ((read 0).prod (read 1))
  let ls := pair_poly.comp ((read 0).prod (read 2))
  let rs := pair_poly.comp ((read 1).prod (read 2))
  let terms := cons' lr (cons' ls (cons' rs (const [])))
  apply ((beq (length_list L) (const 3)).ite terms (const [])).of_enc_eq
  intro r
  obtain _ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩ := r <;> rfl

private theorem occurrences_poly : ComputableInPolyTime occurrences C Os := by
  apply flatMapWithInput (f := fun (_ : CNF Nat) r => rowPairs r) (id' (encIn := C))
  exact rowPairs_poly.comp (snd C R)

private theorem weight_poly : ComputableInPolyTime (fun p : List Occurrence × Key => weight p.1 p.2)
    (encPair Os encKey) I := by
  let Q := encPair Os encKey
  let base := fst Q encOccurrence
  let e := snd Q encOccurrence
  have bin (b : Bool) : ComputableInPolyTime (fun p : List Occurrence × Key => (count p.1 p.2 b : Int)) Q I := by
    have test := bool_and' (beq e.fst' base.snd') (beq e.snd' (const b))
    have scan := filterWithInput (test := fun (p : List Occurrence × Key) (u : Occurrence) =>
      u.1 == p.2 && u.2 == b) (fst Os encKey) test
    exact intBin_natCast_unary.comp ((length_list encOccurrence).comp scan)
  exact intBin_sub' (bin true) (bin false)

theorem coalesce_poly : ComputableInPolyTime coalesce Os Ws := by
  let keys := map (fst encKey B)
  have unique := eraseDupsByWithInput (r := fun (_ : List Occurrence) (u v : Key) => u == v) keys
    (beq (fst (encPair Os encKey) encKey).snd' (snd (encPair Os encKey) encKey))
  have weighted := mapWithInput (f := fun (ts : List Occurrence) (k : Key) => (k,weight ts k))
    unique ((snd Os encKey).prod weight_poly)
  have nonzero : ComputableInPolyTime (fun e : Coupling => e.2 != 0) encCoupling B :=
    bool_not.comp (beq (snd encKey I) (const 0))
  exact (filter nonzero).comp weighted

private theorem acceptsRaw_poly : ComputableInPolyTime acceptsRaw C B := by
  let A := encPair C R
  let r := snd C R
  have flipCode : ComputableInPolyTime flipLiteral L L := (fst N B).prod (bool_not.comp (snd N B))
  let opposite := (map flipCode).comp r
  let size := beq ((length_list L).comp r) (const 3)
  have row := bool_and' size (contains (fst C R) opposite)
  exact allWithInput (test := fun f r => r.length == 3 && f.contains (r.map flipLiteral))
    (id' (encIn := C)) (show ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
      p.2.length == 3 && p.1.contains (p.2.map flipLiteral)) A B from row)

theorem compile_poly : ComputableInPolyTime compile C (encOption encEnergy) := by
  let floor := intBin_neg.comp (intBin_natCast_unary.comp (length_list R))
  let terms := coalesce_poly.comp occurrences_poly
  exact acceptsRaw_poly.ite ((optionSome encEnergy).comp (floor.prod terms)) (const none)

#print axioms coalesce_poly
#print axioms compile_poly

end CanonicalResidual.NAE.QuadraticStar
