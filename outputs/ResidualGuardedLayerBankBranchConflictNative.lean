import ResidualGuardedLayerBankBranchConflictSearch
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Q := encodeQuery
private abbrev A := encPair V V

private theorem apart_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => apart p.1 p.2) (encPair V R) B := by
  let arg := encPair V R
  let x := (fst arg L).fst'
  let l := (snd arg L).fst'
  exact allWithInput (test := fun (p : Names × Clause Nat) z => !p.1.contains z.1) (snd V R)
    (bool_not.comp (contains x l))

theorem exclude_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => exclude p.1 p.2) (encPair C V) C := by
  let arg := encPair C V
  exact filterWithInput (test := fun (p : CNF Nat × Names) r => apart p.2 r) (fst C V)
    (apart_poly.comp ((fst arg R).snd'.prod (snd arg R)))

private theorem without_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => without p.1 p.2) (encPair C R) C := by
  let arg := encPair C R
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) r => r != p.2) (fst C R)
    (bool_not.comp (beq (snd arg R) (fst arg R).snd'))

private theorem shrink_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => shrink p.1 p.2) (encPair C R) C :=
  (TwoSAT.computableInPolyTime_solve.comp without_poly).ite (fst C R) without_poly

theorem core_poly : ComputableInPolyTime core C C := by
  apply foldl_of_bounded_growth id' id' shrink_poly (growth := 0)
  intro f r
  simpa only [Nat.add_zero] using length_encList_sublist R (shrink_sublist f r)

private theorem coreNames_poly :
    ComputableInPolyTime (fun f => (core f).distinctVars) C V :=
  (CNF.computableInPolyTime_distinctVars N).comp core_poly

attribute [local irreducible] packed discover TwoSAT.solve core exclude BinaryFrameMonomials.center search

theorem packed_poly (k : Nat) : ComputableInPolyTime (packed k) C B := by
  induction k with
  | zero => exact (const true (encIn := C)).of_enc_eq (fun f => by rw [packed])
  | succ k ih =>
    have tail := exclude_poly.comp ((id' (encIn := C)).prod coreNames_poly)
    exact (TwoSAT.computableInPolyTime_solve.ite (const false) (ih.comp tail)).of_enc_eq
      (fun f => by rw [packed]; rfl)

private theorem terminal_poly :
    ComputableInPolyTime (fun f : CNF Nat => some ([],BinaryFrameMonomials.center f)) C (encOption A) :=
  (optionSome A).comp ((const ([] : Names) (encOut := V)).prod BinaryFrameMonomials.center_poly)

theorem discover_poly (k : Nat) : ComputableInPolyTime (discover k) C (encOption A) := by
  induction k with
  | zero =>
    exact (TwoSAT.computableInPolyTime_solve.ite terminal_poly (const none)).of_enc_eq
      (fun f => by rw [discover])
  | succ k ih =>
    let arg := encPair C N
    let name := snd C N
    let single := cons' name (const ([] : Names) (encOut := V))
    let next := ih.comp (exclude_poly.comp ((fst C N).prod single))
    let withName := cons' (fst arg A).snd' (snd arg A).fst'
    let lifted := (optionSome A).comp (withName.prod (snd arg A).snd')
    let offer := optionElimWithInput (body := fun (p : CNF Nat × Nat) o => some (extend p.2 o))
      next (const none) lifted
    have step : ComputableInPolyTime
        (fun p : CNF Nat × Nat => (discover k (exclude p.1 [p.2])).map (extend p.2)) arg (encOption A) :=
      offer.of_enc_eq (fun p => by
        change (encOption A) ((discover k (exclude p.1 [p.2])).map (extend p.2)) =
          (encOption A) (Option.elim (discover k (exclude p.1 [p.2])) none (fun o => some (extend p.2 o)))
        cases discover k (exclude p.1 [p.2]) <;> rfl)
    let descent := findSome_poly (offer := fun f v => (discover k (exclude f [v])).map (extend v)) coreNames_poly step
    exact (TwoSAT.computableInPolyTime_solve.ite terminal_poly descent).of_enc_eq
      (fun f => by rw [discover])

theorem recover_poly (k : Nat) : ComputableInPolyTime (recover k) C (encOption A) :=
  (packed_poly (k+1)).ite (const none) (discover_poly k)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) Q (encOption B) := by
  let repaired := (recover_poly k).comp board_poly
  have result : ComputableInPolyTime (fun p : Query × Repair => some (search k p.1 p.2.1 p.2.2))
      (encPair Q A) (encOption B) := (optionSome B).comp (search_poly k)
  let compiled := optionElimWithInput (body := fun (q : Query) (o : Repair) => some (search k q o.1 o.2))
    repaired (const none) result
  exact compiled.of_enc_eq (fun q => by
    change (encOption B) (run k q) =
      (encOption B) (Option.elim (recover k (board q)) none (fun o => some (search k q o.1 o.2)))
    unfold run
    cases recover k (board q) <;> rfl)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q (encOption B) :=
  (run_poly k).comp normalize_poly

theorem checked_poly (k : Nat) : ComputableInPolyTime (checked k) (encPair C Q) (encOption B) :=
  (beq (fst C Q) (source_poly.comp (snd C Q))).ite ((solve_poly k).comp (snd C Q)) (const none)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board
