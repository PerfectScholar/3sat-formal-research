import ResidualAffineWidthTwo
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineWidthTwo

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encNames encSystem)

theorem negate_poly : ComputableInPolyTime negate encEqn encEqn := by
  have mk : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
      (encPair encNames encBool) encEqn := by fun_prop
  exact mk.comp ((encAffineEquation_vars_polyTime encNat id').prod
    (bool_not.comp (encAffineEquation_rhs_polyTime encNat id')))

theorem implies_poly : ComputableInPolyTime implies (encPair encSystem encEqn) encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (cons' (negate_poly.comp (snd encSystem encEqn)) (fst encSystem encEqn)))

private abbrev encSupports := encList encNames

theorem supports_poly : ComputableInPolyTime supports encNames encSupports := by
  have one : ComputableInPolyTime (fun v : Nat => [v]) encNat encNames :=
    cons' id' (const ([] : List Nat))
  have two : ComputableInPolyTime (fun p : Nat × Nat => [p.1,p.2]) (encPair encNat encNat) encNames :=
    cons' (fst encNat encNat) (one.comp (snd encNat encNat))
  have rows : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map fun w => [p.2,w])
      (encPair encNames encNat) encSupports := by
    let arg := encPair encNames encNat
    exact mapWithInput (fst encNames encNat) (two.comp ((fst arg encNat).snd'.prod (snd arg encNat)))
  have pairs := flatMapWithInput (encB := encNames)
    (f := fun (ns : List Nat) v => ns.map fun w => [v,w]) (id' (encIn := encNames)) rows
  exact cons' (const ([] : List Nat)) (listAppend' (map one) pairs)

theorem alternatives_poly : ComputableInPolyTime alternatives encNames encSystem := by
  have row (b : Bool) : ComputableInPolyTime (fun vs : List Nat => AffineEquation.mk vs b) encNames encEqn := by
    have mk : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
        (encPair encNames encBool) encEqn := by fun_prop
    exact mk.comp (id'.prod (const b))
  exact cons' (row false) (cons' (row true) (const ([] : Equations)))

theorem candidates_poly : ComputableInPolyTime candidates encSystem encSystem := by
  unfold candidates
  exact flatMapWithInput (supports_poly.comp AffineRows.labels_poly)
    (alternatives_poly.comp (snd encSystem encNames))

theorem consequences_poly : ComputableInPolyTime consequences encSystem encSystem :=
  filterWithInput candidates_poly implies_poly

attribute [local irreducible] consequences XORSAT.solve

theorem replace_poly : ComputableInPolyTime replace encSystem (encOption encSystem) := by
  let both := encPair encSystem encSystem
  have checked := allWithInput (test := fun (p : Equations × Equations) e => implies (p.2,e))
    (fst encSystem encSystem) (implies_poly.comp ((fst both encEqn).snd'.prod (snd both encEqn)))
  let data := (id' (encIn := encSystem)).prod consequences_poly
  have out := (optionSome encSystem).comp (snd encSystem encSystem)
  exact ((checked.ite out (const none)).comp data).of_enc_eq (fun _ => rfl)

private theorem flatMap_count {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (same : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons h t ih => simp [ih,same,Nat.succ_mul,Nat.add_comm]

theorem candidates_count (F : Equations) : (candidates F).length = 2 *
    (1 + (XORSAT.labels F).length + (XORSAT.labels F).length ^ 2) := by
  let ns := XORSAT.labels F
  have paired := flatMap_count ns (fun v => ns.map fun w => [v,w]) ns.length (fun _ => List.length_map ..)
  have all := flatMap_count (supports ns) alternatives 2 (fun _ => rfl)
  change ((supports ns).flatMap alternatives).length = 2 * (1 + ns.length + ns.length ^ 2)
  rw [all]
  simp only [supports,List.length_cons,List.length_append,List.length_map,paired,pow_two]
  omega

theorem consequences_count (F : Equations) : (consequences F).length ≤ 2 *
    (1 + (XORSAT.labels F).length + (XORSAT.labels F).length ^ 2) := by
  unfold consequences
  exact (List.length_filter_le _ _).trans_eq (candidates_count F)

end CanonicalResidual.PhaseJoin.AffineWidthTwo

#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.replace_poly
#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.consequences_count
