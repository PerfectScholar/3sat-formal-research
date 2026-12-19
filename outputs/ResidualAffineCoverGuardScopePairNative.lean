import ResidualAffineCoverGuardScopePairClosure
import ResidualAffineCoverGuardRankFourDirectNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineCoverLeaf (Query)
open Linear (query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross cross_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make_poly shift_poly)

set_option maxRecDepth 14000
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev P := encPair R R
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev T := encPair C D
private abbrev H := encPair P G
private abbrev O := encOption G
private abbrev U := encList O

theorem pairTwo_poly : ComputableInPolyTime pairTwo P O := by
  let width := (length_list encNat).comp mentions_poly
  let three := beq width (const (encOut := encUnary) 3)
  let found := optionMapWithInput
    (f := fun p v => interpolate (mentions p) v (fill p) (fill (p.2,p.1))) pivot_poly interpolate_poly
  exact three.ite found (const none)

theorem pick_poly : ComputableInPolyTime pick C (encOption H) := by
  have single : ComputableInPolyTime offer P (encOption H) :=
    optionMapWithInput (f := fun p g => (p,g)) pairTwo_poly id'
  exact findSome_poly (offer := fun (_ : CNF Nat) p => offer p) (cross_poly R) (single.comp (snd C P))

private theorem stripClause_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => stripClause p.1 p.2) (encPair C R) C := by
  let target := (fst (encPair C R) R).snd'
  let row := snd (encPair C R) R
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) c => c != p.2)
    (fst C R) (bool_not.comp (beq row target))

theorem step_poly : ComputableInPolyTime step T T := by
  let current := fst T H
  let hit := snd T H
  let remaining := stripClause_poly.comp (current.fst'.prod hit.fst'.fst')
  let rest := stripClause_poly.comp (remaining.prod hit.fst'.snd')
  let added := cons' hit.snd' current.snd'
  exact optionElimWithInput (body := merge) (pick_poly.comp (fst C D)) id' (rest.prod added)

private def pool (f : CNF Nat) : List (Option Equations) := (cross f).map pairTwo

private theorem pool_poly : ComputableInPolyTime pool C U := (map pairTwo_poly).comp (cross_poly R)

private def capacity (f : CNF Nat) : Nat :=
  2 * (C f).length + 1 + (C f).length * (2 * (U (pool f)).length + 1)

theorem rounds_bits (f : CNF Nat) (n : Nat) (cap : n ≤ f.length) :
    (T (step^[n] (f,[]))).length ≤ capacity f := by
  let st : Packed := step^[n] (f,[])
  obtain ⟨orig,count,generated⟩ := rounds_invariants f n
  have rawBound : (C st.1).length ≤ (C f).length := length_encList_sublist R orig
  have rowBound : st.2.length ≤ (C f).length :=
    count.trans (cap.trans (length_le_length_encList R f))
  have size (g : Equations) (inResult : g ∈ st.2) : (G g).length ≤ (U (pool f)).length := by
    obtain ⟨p,used,built⟩ := generated g inResult
    have found : some g ∈ pool f := List.mem_map.mpr ⟨p,used,built⟩
    have length := length_le_encList_of_mem O found
    change (O (some g)).length ≤ (U (pool f)).length at length
    simp only [O,encOption_some,List.length_cons] at length
    omega
  have newBound := (length_encList_le G st.2 size).trans (Nat.mul_le_mul_right _ rowBound)
  change (T st).length ≤ capacity f
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 rawBound) 1) newBound

theorem close_poly : ComputableInPolyTime close C T := by
  let input : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have stock := pool_poly.polyBounded_length
  have bounds : PolyBounded (fun f : CNF Nat => (C f).length) capacity :=
    (((PolyBounded.const 2).mul input).add (.const 1)).add
      (input.mul (((PolyBounded.const 2).mul stock).add (.const 1)))
  exact iterate (length_list R) (id'.prod (const [])) step_poly bounds rounds_bits

theorem compile_poly : ComputableInPolyTime compile T Q :=
  (const []).prod (listAppend' (snd C D) ((map make_poly).comp (fst C D)))

theorem run_poly : ComputableInPolyTime run C (encOption encBool) :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (AffineCoverPairClosure.run_poly.comp (compile_poly.comp (close_poly.comp shift_poly))) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair

