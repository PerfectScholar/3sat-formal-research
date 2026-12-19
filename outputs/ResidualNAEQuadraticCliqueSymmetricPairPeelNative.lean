import ResidualNAEQuadraticCliqueSymmetricPairPeelStorage
import ResidualNAEQuadraticCliqueSymmetricPairRootNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Iteration (Feasible)

set_option maxHeartbeats 2850000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ws := encList encCoupling
private abbrev D := encState
private abbrev P := encPair D K
private abbrev V := encPair P Ks
private abbrev A := (State × Key) × List Key
private abbrev T := encPair V I
private abbrev O := encOption D
private abbrev E := encEnergy

private theorem without_poly : ComputableInPolyTime (fun p : List Key × List Key => without p.1 p.2)
    (encPair Ks Ks) Ks := by
  let C := encPair Ks Ks
  let test := bool_not.comp (contains (fst C K).snd' (snd C K))
  exact filterWithInput (test := fun (p : List Key × List Key) q => !(p.2.contains q)) (fst Ks Ks) test

private theorem paid_state_poly : ComputableInPolyTime (fun p : A × Int =>
    paidState p.1.1.1 p.1.1.2 p.1.2 p.2) T D := by
  let input := fst V I
  let es := input.fst'.fst'.fst'
  let ps := input.fst'.fst'.snd'
  let root := input.fst'.snd'
  let branch := input.snd'
  let weight := intBin_add' (lock_poly.comp (es.prod root)) (snd V I)
  let new := (edge_poly.comp root).prod weight
  let rest := without_poly.comp ((erase_poly.comp (ps.prod root)).prod branch)
  exact (cons' new es).prod (cons' root rest)

private theorem offer_poly : ComputableInPolyTime (fun p : A => offer p.1.1 p.1.2 p.2) V O := by
  let s := (fst P Ks).fst'
  let p := (fst P Ks).snd'
  let q := snd P Ks
  let cost := debit_poly.comp (s.fst'.prod (p.prod q))
  let input := fst V I
  let spend := intBin_div' (snd V I) (const 2)
  let es := input.fst'.fst'.fst'
  let root := input.fst'.snd'
  let nonempty := bool_not.comp ((listIsEmpty' K).comp input.snd')
  let bounded := intBin_le' (intBin_add' (lock_poly.comp (es.prod root)) spend) (const 0)
  let ok := bool_and' (bool_and' nonempty (intBin_le' (const 0) spend)) bounded
  let use := (optionSome D).comp (paid_state_poly.comp (input.prod spend))
  have impl := optionElimWithInput (body := fun (p : A) m =>
    if !p.2.isEmpty && decide (0 ≤ m/2) && decide (lock p.1.1.1 p.1.2 + m/2 ≤ 0) then
      some (paidState p.1.1 p.1.2 p.2 (m/2)) else none) cost (const none) (ok.ite use (const none))
  exact impl.of_enc_eq (fun p => by
    cases h : debit p.1.1.1 p.1.2 p.2 <;> simp [offer,h])

private theorem at_root_poly : ComputableInPolyTime (fun p : State × Key => atRoot p.1 p.2) P O := by
  let s := fst D K
  let q := snd D K
  let rest := erase_poly.comp (s.snd'.prod q)
  let parts := branches_poly.comp (s.fst'.prod rest)
  exact findSome_poly (offer := fun (p : State × Key) qs => offer p.1 p.2 qs) parts offer_poly

theorem next_poly : ComputableInPolyTime next D O := by
  have scan := findSome_poly (offer := atRoot) (snd Ws Ks) at_root_poly
  exact symmetric_bias_poly.ite scan (const none)

theorem step_poly : ComputableInPolyTime step D D :=
  optionGetDWithInput next_poly (id' (encIn := D))

theorem close_poly : ComputableInPolyTime close D D := by
  let n : PolyBounded (fun s : State => (D s).length) (fun s => (D s).length) := PolyBounded.self
  let rowCount := (PolyBounded.const 2).mul n
  let rowBits := ((PolyBounded.const 2).mul (((PolyBounded.const 7).mul n).add (.const 4))).add (.const 1)
  let keys := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  have cap : PolyBounded (fun s : State => (D s).length) (fun s => storageCap (D s).length) :=
    ((((PolyBounded.const 2).mul rowCount).mul rowBits).add (.const 1)).add keys
  let count := (length_list K).comp (snd Ws Ks)
  exact iterateWith (par := id) (step := fun (_ : State) s => step s)
    (id' (encIn := D)) count (id' (encIn := D)) (step_poly.comp (snd D D)) cap
    (fun s i h => storage_reachable s i h)

theorem iterated_check_poly : ComputableInPolyTime (fun s : State => iteratedCheck s.1 s.2) D B := by
  have start : ComputableInPolyTime (fun s : State => combinedRootCheck s.1 s.2) D B :=
    bool_or' MatrixGuard.combined_check_poly root_check_poly
  exact bool_or' start (start.comp close_poly)

theorem recognize_after_peel_poly : ComputableInPolyTime recognizeAfterPeel E (encOption E) :=
  recognize_with_poly iterated_check_poly

#print axioms next_poly
#print axioms close_poly
#print axioms iterated_check_poly
#print axioms recognize_after_peel_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel
