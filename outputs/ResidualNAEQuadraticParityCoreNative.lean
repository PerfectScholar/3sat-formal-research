import ResidualNAEQuadraticParityCoreStorage
import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations equations_poly)

set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev I := encIntBin
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev R := encCapacity
private abbrev Rs := encCapacities
private abbrev S := encAccount

theorem pins_solver_poly :
    ComputableInPolyTime (fun ps : Pins => XORSAT.solve (equations ps)) Ps B :=
  XORSAT.computableInPolyTime_solve.comp equations_poly

theorem without_poly :
    ComputableInPolyTime (fun p : Pins × Pin => without p.1 p.2) (encPair Ps P) Ps := by
  let K := encPair Ps P
  let seen := beq (snd K P) (fst K P).snd'
  exact filterWithInput (test := fun (p : Pins × Pin) q => q != p.2)
    (fst Ps P) (bool_not.comp seen)

private theorem eraseRedundant_poly :
    ComputableInPolyTime (fun p : Pins × Pin => eraseRedundant p.1 p.2) (encPair Ps P) Ps :=
  (pins_solver_poly.comp without_poly).ite (fst Ps P) without_poly

theorem core_poly : ComputableInPolyTime core Ps Ps :=
  foldl_of_bounded_growth (step := eraseRedundant) id' id' eraseRedundant_poly (growth := 0)
    (fun ps p => by simpa only [Nat.add_zero] using
      list_encoding_le P (eraseRedundant_sublist ps p))

private theorem positive_poly : ComputableInPolyTime positive R B :=
  bool_not.comp (beq (snd P N) (const 0))

theorem initial_poly : ComputableInPolyTime initial Ws Rs := by
  let key := fst encKey I
  let k := snd encKey I
  have loops := beq key.fst' key.snd'
  have preferred : ComputableInPolyTime Budget.preferred W B := intBin_lt' (const 0) k
  have penalty := binary_mul.comp ((const 2).prod (intBin_natAbs.comp k))
  have emitted := (key.prod preferred).prod penalty
  exact (filter positive_poly).comp ((map emitted).comp (filter (bool_not.comp loops)))

private theorem min_nat_poly :
    ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) (encPair N N) N := by
  simpa only [Nat.min_def] using binary_le.ite_decide (fst N N) (snd N N)

private theorem minimum_poly :
    ComputableInPolyTime (fun ns : List Nat => ns.min?.getD 0) (encList N) N := by
  have front := listHeadDWithInput (id' (encIn := encList N)) (const 0)
  have folded := foldl_of_bounded_growth (step := min) id' front min_nat_poly (growth := 0)
    (fun x y => by simpa only [Nat.add_zero] using nat_encoding_le (Nat.min_le_left x y))
  apply folded.of_enc_eq
  intro ns
  cases ns with
  | nil => rfl
  | cons n ns =>
    change encNat (((n::ns).min?).getD 0) = encNat (ns.foldl min (min n n))
    rw [List.min?_cons',Option.getD_some,min_self]

theorem pay_poly :
    ComputableInPolyTime (fun p : Capacities × Pins => pay p.1 p.2) (encPair Rs Ps) N := by
  let K := encPair Rs Ps
  have matched := contains (fst K R).snd' (snd K R).fst'
  have someRows := filterWithInput (test := fun (p : Capacities × Pins) r => p.2.contains r.1)
    (fst Rs Ps) matched
  exact minimum_poly.comp ((map (snd P N)).comp someRows)

theorem reduce_poly :
    ComputableInPolyTime (fun p : (Pins × Nat) × Capacities => reduce p.2 p.1.1 p.1.2)
      (encPair (encPair Ps N) Rs) Rs := by
  let K := encPair Ps N
  let J := encPair K Rs
  let ctx := (fst J R).fst'
  let r := snd J R
  let picked := contains ctx.fst' r.fst'
  let left := picked.ite (binary_sub' r.snd' ctx.snd') r.snd'
  have debitCode := mapWithInput (f := fun (p : (Pins × Nat) × Capacities) r =>
    debit p.1.1 p.1.2 r) (snd K Rs) (r.fst'.prod left)
  exact (filter positive_poly).comp debitCode

theorem tick_poly : ComputableInPolyTime tick S S := by
  let rows := snd N Rs
  let ps := (map (fst P N)).comp rows
  let A := encPair S Ps
  let s := fst S Ps
  let found := snd S Ps
  have price := pay_poly.comp (s.snd'.prod found)
  have after := reduce_poly.comp ((found.prod price).prod s.snd')
  have settle := (binary_add' s.fst' price).prod after
  exact (pins_solver_poly.comp ps).ite id' (settle.comp (id'.prod (core_poly.comp ps)))

theorem assess_poly : ComputableInPolyTime assess Rs S :=
  ComputableInPolyTime.iterate (count := List.length) (init := fun cs => (0,cs)) (step := tick)
    (length_list R) ((const 0).prod id') tick_poly storage_poly (fun cs i _ => storage_reachable cs i)

#print axioms core_poly
#print axioms initial_poly
#print axioms tick_poly
#print axioms assess_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore
