import ResidualAffineSignalFreeProjection
import ResidualAffineSignalProjectionNative

namespace CanonicalResidual.AffineSignalProjection.FreeProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 5800
set_option maxHeartbeats 2100000

private abbrev N := encNat
private abbrev B := encBool
private abbrev S := encList N
private abbrev SS := encList S
private abbrev E := encAffineEquation N
private abbrev ES := encList E
private abbrev BN := encPair N E
private abbrev BNs := encList BN
private abbrev L := encPair S B
private abbrev F := encCNFOver S
private abbrev T := encPair SS S

theorem supports_poly : ComputableInPolyTime supports F SS :=
  (CanonicalResidual.AutarkyProfile.dedup_poly S).comp
    ((ComputableInPolyTime.map (fst S B)).comp (flatten L))

private theorem vocabulary_poly : ComputableInPolyTime vocabulary F S :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp ((flatten N).comp supports_poly)

private theorem normalizeSupport_poly : ComputableInPolyTime normalizeSupport (encPair S S) S := by
  let input := encPair S S
  let q := fst input N
  let n := snd input N
  have bits : ComputableInPolyTime (fun p : Signal × Nat => p.1.map fun u => decide (u = p.2))
      (encPair S N) encBits := by fun_prop
  let coef := XORSAT.computableInPolyTime_sum.comp (bits.comp (q.snd'.prod n))
  exact filterWithInput (test := fun (p : List Nat × Signal) i => XORSAT.coefficient p.2 i)
    (fst S S) coef

private theorem relabelWith_poly {Q U V : Type} (q : Q ↪ List Bool) (u : U ↪ List Bool)
    (v : V ↪ List Bool) {assign : Q × U → V}
    (code : ComputableInPolyTime assign (encPair q u) v) :
    ComputableInPolyTime (fun p : Q × CNF U => p.2.relabel fun s => assign (p.1,s))
      (encPair q (encCNFOver u)) (encCNFOver v) := by
  let ul := encPair u B
  let ur := encList ul
  let job := encPair q ur
  let qCtx := (fst job ul).fst'
  let lit := snd job ul
  let literal := (code.comp (qCtx.prod lit.fst')).prod lit.snd'
  have row : ComputableInPolyTime
      (fun p : Q × Clause U => p.2.relabel fun s => assign (p.1,s)) job (encList (encPair v B)) :=
    mapWithInput (encB := encPair v B) (f := fun (p : Q × Clause U) (l : Literal U) =>
      (assign (p.1,l.1),l.2)) (snd q ur) literal
  let outer := fst (encPair q (encCNFOver u)) ur
  let current := snd (encPair q (encCNFOver u)) ur
  exact mapWithInput (f := fun (p : Q × CNF U) r => r.relabel fun s => assign (p.1,s))
    (snd q (encCNFOver u)) (row.comp (outer.fst'.prod current))

theorem normalize_poly : ComputableInPolyTime normalize F F :=
  (relabelWith_poly S S S normalizeSupport_poly).comp (vocabulary_poly.prod id')

private theorem unitRows_poly : ComputableInPolyTime unitRows T ES := by
  let q := fst T S
  let s := snd T S
  let bit := beq s q.snd'
  let row := encAffineEquation_mk_polyTime N s bit
  exact mapWithInput (f := fun (p : List Signal × Signal) s => (⟨s,s == p.2⟩ : AffineEquation Nat))
    (fst SS S) row

theorem free_poly : ComputableInPolyTime free T B := XORSAT.computableInPolyTime_solve.comp unitRows_poly

theorem residue_poly : ComputableInPolyTime residue SS SS :=
  filterWithInput (test := fun (ss : List Signal) s => !free (ss,s)) id' (bool_not.comp free_poly)

private theorem number_poly : ComputableInPolyTime number T N :=
  unary_to_binary.comp (idxOfWithInput (fst SS S) (snd SS S))

private theorem binding_poly : ComputableInPolyTime binding T BN :=
  number_poly.prod (encAffineEquation_mk_polyTime N (snd SS S) (const false))

theorem prepare_poly : ComputableInPolyTime prepare F (encPair encCNF BNs) := by
  let code := relabelWith_poly SS S N number_poly
  let setup := supports_poly.prod (id' (encIn := F))
  let bindings := mapWithInput (f := fun (ss : List Signal) s => binding (ss,s)) residue_poly binding_poly
  exact ((code.comp setup).prod (bindings.comp supports_poly)).comp normalize_poly

theorem strip_poly : ComputableInPolyTime strip F (encOption F) :=
  project_poly.comp prepare_poly

end CanonicalResidual.AffineSignalProjection.FreeProjection
