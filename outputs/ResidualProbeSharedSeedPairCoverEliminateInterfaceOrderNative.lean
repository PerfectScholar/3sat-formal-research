import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrder
import ResidualProbeSharedSeedPairCoverEliminateHeldOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverEliminate.Scope (Scopes)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := encList Ns
private abbrev M := encOption Ns
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList T
private abbrev ScopeInput := encPair N S
private abbrev Offered := (Nat × Scopes) × List Nat
private abbrev OfferInput := encPair ScopeInput Ns

set_option maxHeartbeats 1500000

theorem fits_poly :
    ComputableInPolyTime (fun p : Offered => fits p.1.1 p.1.2 p.2) OfferInput B := by
  let ctx := fst ScopeInput Ns
  let held := snd ScopeInput Ns
  let request := fst OfferInput N
  let name := snd OfferInput N
  have available := Scope.names_poly.comp request.fst'.snd'
  have active := allWithInput (test := fun (p : Offered) x => (Scope.names p.1.2).contains x)
    held (contains available name)
  have count := unary_to_binary.comp ((length_list N).comp held)
  have cap := binary_add' ctx.fst' (const 1)
  exact bool_and' (binary_le' count cap) active

theorem atInterface_poly :
    ComputableInPolyTime (fun p : Offered => atInterface p.1.1 p.1.2 p.2) OfferInput M := by
  let ctx := fst ScopeInput Ns
  let held := snd ScopeInput Ns
  let normalized := (AutarkyProfile.dedup_poly N).comp held
  have test := fits_poly.comp (ctx.prod normalized)
  have planned := Held.privateOrder_poly.comp ((normalized.prod ctx.fst').prod ctx.snd')
  let packet := encPair OfferInput Ns
  have combined := optionMapWithInput (f := fun (p : Offered) order => order ++ p.2.dedup)
    planned (listAppend' (snd OfferInput Ns) (normalized.comp (fst OfferInput Ns)))
  exact (test.ite combined (const none)).of_enc_eq (fun _ => rfl)

private theorem extend_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => extend p.1 p.2) (encPair Ns Ns) S := by
  let src := encPair Ns Ns
  let left := fst src N
  let x := snd src N
  let next := encPair N Ns
  have compare := binary_lt' (fst next N).fst' (snd next N)
  have lower := allWithInput (test := fun (p : Nat × List Nat) y => decide (p.1 < y))
    (snd N Ns) compare
  have kept := filterWithInput (test := fun (p : List Nat × List Nat) x =>
    p.2.all (fun y => decide (x < y))) (fst Ns Ns) (lower.comp (x.prod left.snd'))
  exact mapWithInput (f := fun (p : List Nat × List Nat) x => x :: p.2)
    kept (cons' x left.snd')

theorem candidates_poly (k : Nat) : ComputableInPolyTime (candidates k) Ns S := by
  induction k with
  | zero => exact const [[]]
  | succ k ih => exact flatMapWithInput (f := extend) ih extend_poly

attribute [local irreducible] atInterface candidates

theorem schedule_poly (k : Nat) :
    ComputableInPolyTime (fun p : Nat × Scopes => schedule k p.1 p.2) ScopeInput M :=
  Blocks.findSome_poly (offer := fun (p : Nat × Scopes) held => atInterface p.1 p.2 held)
    ((candidates_poly k).comp (Scope.names_poly.comp (snd N S))) atInterface_poly

attribute [local irreducible] schedule Order.answer

theorem solve_poly (k width : Nat) :
    ComputableInPolyTime (fun p : Nat × Network => solve k p.1 width p.2) (encPair N Net) (encOption B) := by
  let ctx := encPair N Net
  have planned := (schedule_poly k).comp ((const width).prod (Blocks.erase_poly.comp (snd N Net)))
  have replay := (Order.answer_poly width).comp ((fst ctx Ns).prod (snd ctx Ns))
  exact (optionElimWithInput (body := fun (p : Nat × Network) order =>
    Order.answer p.1 width order p.2) planned (const none) replay).of_enc_eq (fun p => by
      cases h : schedule k width (Scope.erase p.2) <;> simp [solve,h,Function.comp_apply])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface
