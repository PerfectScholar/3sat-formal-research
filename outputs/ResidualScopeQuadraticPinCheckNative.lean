import ResidualScopeQuadraticPinCheck
import ResidualScopeQuadraticMomentsNative

/-! The shared preparation and all pinned XOR calls use binary polynomial time. -/
namespace CanonicalResidual.NAE.QuadraticMoments.PinCheck

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)
open SameScopeTrim (Table)
open ScopeConsistency (Tables Word)
open SharedSelectors (Lit)

private abbrev B := encBool
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev PS := encList L
private abbrev P := encPair N N
private abbrev PN := encList P
private abbrev PP := encPair encSystem PN
private abbrev NS := encList N
private abbrev W := encList B
private abbrev T := encPair NS (encList W)
private abbrev TS := encList T

private theorem rowPairs_poly : ComputableInPolyTime rowPairs R PN := by
  let x := (accessor_poly 0).fst'
  let y := (accessor_poly 1).fst'
  let z := (accessor_poly 2).fst'
  exact cons' (x.prod y) (cons' (x.prod z) (cons' (y.prod z) (const [])))

theorem prepare_poly : ComputableInPolyTime prepare C PP :=
  equations_poly.prod ((AutarkyProfile.dedup_poly P).comp
    (flatMapWithInput (f := fun (_ : CNF Nat) => rowPairs) id' (rowPairs_poly.comp (snd C R))))

private theorem makeEq_poly : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
    (encPair NS B) encEqn := by fun_prop

private theorem pin_poly : ComputableInPolyTime pin L encEqn :=
  makeEq_poly.comp ((cons' (atom_poly.comp (fst N B)) (const [])).prod (snd N B))

set_option maxHeartbeats 800000 in
private theorem product_poly : ComputableInPolyTime (fun p : Lit × Nat => product p.1 p.2) (encPair L N) encEqn := by
  let x := snd L N
  let v := fst L N
  let first := pair_poly.comp (v.fst'.prod x)
  let later := v.snd'.ite (cons' (atom_poly.comp x) (const [])) (const [])
  exact makeEq_poly.comp ((cons' first later).prod (const false))

private theorem pairDemands_poly : ComputableInPolyTime
    (fun p : (PairNames × Lit) × (Nat × Nat) => productIf p.1.2 p.2.1 p.2.2 ++ productIf p.1.2 p.2.2 p.2.1)
    (encPair (encPair PN L) P) encSystem := by
  let v := (fst (encPair PN L) P).snd'
  let pair := snd (encPair PN L) P
  let first := pair.fst'
  let last := pair.snd'
  let left := (decide_eq' first v.fst').ite (cons' (product_poly.comp (v.prod last)) (const [])) (const [])
  let right := (decide_eq' last v.fst').ite (cons' (product_poly.comp (v.prod first)) (const [])) (const [])
  exact (listAppend' left right).of_enc_eq (fun p => by
    apply congrArg encSystem
    by_cases h : p.2.1 = p.1.2.1 <;> by_cases k : p.2.2 = p.1.2.1 <;> simp [productIf,h,k])

private theorem demands_poly : ComputableInPolyTime (fun p : PairNames × Lit => demands p.1 p.2)
    (encPair PN L) encSystem :=
  cons' (pin_poly.comp (snd PN L))
    (flatMapWithInput (f := fun (p : PairNames × Lit) k => productIf p.2 k.1 k.2 ++ productIf p.2 k.2 k.1)
      (fst PN L) pairDemands_poly)

theorem conditioned_poly : ComputableInPolyTime (fun p : Prepared × Pins => conditioned p.1 p.2)
    (encPair PP PS) encSystem := by
  let p := fst PP PS
  let xs := snd PP PS
  let render := demands_poly.comp ((fst (encPair PP PS) L).fst'.snd'.prod (snd (encPair PP PS) L))
  exact listAppend' p.fst' (flatMapWithInput
    (f := fun (p : Prepared × Pins) v => demands p.1.2 v) xs render)

theorem accepts_poly : ComputableInPolyTime (fun p : Prepared × Pins => accepts p.1 p.2) (encPair PP PS) B :=
  XORSAT.computableInPolyTime_solve.comp conditioned_poly

private theorem tagPins_poly : ComputableInPolyTime (fun p : List Nat × Word => tagPins p.1 p.2)
    (encPair NS W) PS := by
  let Q := encPair NS W
  let v := snd Q N
  let record := (binary_mul' (const 2) v).prod
    (SameScopeTrim.value_poly.comp ((fst Q N).prod v))
  exact mapWithInput (f := fun (p : List Nat × Word) v => (2*v,SameScopeTrim.value p.1 p.2 v))
    (fst NS W) record

theorem dead_poly : ComputableInPolyTime (fun p : Prepared × Tables => dead p.1 p.2)
    (encPair PP TS) B := by
  let Q := encPair PP TS
  let H := encPair Q T
  let plan := (fst H W).fst'.fst'
  let ns := (fst H W).snd'.fst'
  let w := snd H W
  have check : ComputableInPolyTime
      (fun p : ( (Prepared × Tables) × Table) × Word => !(accepts p.1.1.1 (tagPins p.1.2.1 p.2)))
      (encPair H W) B :=
    bool_not.comp (accepts_poly.comp (plan.prod (tagPins_poly.comp (ns.prod w))))
  have local_ := allWithInput (test := fun (p : (Prepared × Tables) × Table) w =>
    !(accepts p.1.1 (tagPins p.2.1 w)))
    (snd Q T).snd' check
  exact anyWithInput (snd PP TS) local_

private theorem tryPrepared_poly : ComputableInPolyTime (fun p : Prepared × CNF Nat => tryPrepared p.1 p.2)
    (encPair PP C) O := by
  let p := fst PP C
  let ts := (ScopePairLift.lift_poly.comp ScopeConsistency.tables_poly).comp (snd PP C)
  let all := dead_poly.comp (p.prod ts)
  let baseline := XORSAT.computableInPolyTime_solve.comp p.fst'
  exact baseline.ite (all.ite (const (some false)) (const none)) (const (some false))

set_option maxHeartbeats 850000 in
theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact width.ite (tryPrepared_poly.comp ((prepare_poly.comp SharedSelectors.compile_poly).prod id')) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ScopeAffineFeedback.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (got : run f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt f with
  | none => exact ScopeAffineFeedback.run_exact (by simpa [run,h] using got)
  | some _ => exact attempt_exact (h.trans (by simpa [run,h] using got))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ScopeAffineFeedback.run_poly
    ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : attempt f <;> simp [run,h])

private theorem beforeAccepted {f : CNF Nat} {b : Bool} (h : QuadraticMoments.attempt f = some b) :
    attempt f = some b := by
  unfold QuadraticMoments.attempt at h
  split at h
  · rename_i ok
    have ⟨width,miss⟩ := Bool.and_eq_true_iff.mp ok
    have rejected : XORSAT.solve (prepare (SharedSelectors.compile f)).1 = false := by
      change !(XORSAT.solve (prepare (SharedSelectors.compile f)).1) = true at miss
      cases test : XORSAT.solve (prepare (SharedSelectors.compile f)).1 <;> simp_all
    obtain rfl := Option.some.inj h
    simp [attempt,width,tryPrepared,rejected]
  · contradiction

theorem retains_preceding {f : CNF Nat} {b : Bool} (before : QuadraticMoments.run f = some b) :
    run f = some b := by
  cases early : attempt f with
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact early).trans
      (QuadraticMoments.run_exact before).symm)
    simp [run,early,eq]
  | none =>
    cases prev : QuadraticMoments.attempt f with
    | some c => cases early.symm.trans (beforeAccepted prev)
    | none => simpa [run,early,QuadraticMoments.run,prev] using before

end CanonicalResidual.NAE.QuadraticMoments.PinCheck
