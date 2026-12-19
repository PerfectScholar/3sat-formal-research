import ResidualThreeGuardMatchingSchedule
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardComponents (splitComponents_poly)
open PinSummary.ExteriorScope.GuardMiddleCut
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 720000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev NS := encList N
private abbrev Q := encPair C NS
private abbrev W := encPair R R
private abbrev B := encList W
private abbrev BS := encList B
private abbrev O := encOption C
private abbrev Net := Distributed.encNetwork

private theorem tagged_poly : ComputableInPolyTime tagged Q B := by
  let ctx := encPair Q R
  let r := snd Q R
  let survivor := filterWithInput (test := fun (p : Query × Clause Nat) (l : Literal Nat) => !p.1.2.contains l.1)
    r (bool_not.comp (contains (fst ctx L).fst'.snd' (snd ctx L).fst'))
  exact mapWithInput (f := fun (p : Query) r => (r,interior p.2 r)) (fst C NS) (r.prod survivor)

theorem layout_poly : ComputableInPolyTime layout Q Net := by
  let placed := (listIsEmpty' L).comp (snd R R)
  let base := (map (fst R R)).comp (filter placed)
  let nonempty := filter (bool_not.comp placed)
  let groups := (map (map (fst R R))).comp (splitComponents_poly.comp nonempty)
  exact (base.prod groups).comp tagged_poly

private theorem replace_poly : ComputableInPolyTime replace Q C := by
  let request := fst Q C
  let out := snd Q C
  let source := request.fst'
  have keep := unary_lt' ((length_list R).comp out) ((length_list R).comp source)
  have yes : ComputableInPolyTime (fun p : Query × CNF Nat =>
      if p.2.length < p.1.1.length then p.2 else p.1.1) (encPair Q C) C :=
    (keep.ite out source).of_enc_eq (fun _ => by simp only [Function.comp_apply,decide_eq_true_eq])
  have program := optionElimWithInput
    (body := fun (q : Query) h => if h.length < q.1.length then h else q.1)
    project_poly (fst C NS) yes
  exact program.of_enc_eq (fun q => by cases h : project q <;> simp [replace,h])

theorem sweep_poly : ComputableInPolyTime sweep Q C := by
  have emit := replace_poly.comp ((snd Net C).prod Distributed.boundary_poly)
  have batches := flatMapWithInput (f := fun (p : Distributed.Network) g => replace (g,Distributed.boundary p g))
    (snd C (encList C)) emit
  exact (listAppend' (fst C (encList C)) batches).comp layout_poly

private theorem above_poly : ComputableInPolyTime (fun p : List Nat × Nat => above p.1 p.2) (encPair NS N) NS := by
  let x := fst (encPair NS N) N
  exact filterWithInput (test := fun (p : List Nat × Nat) n => decide (p.2 < n))
    (fst NS N) (binary_lt' x.snd' (snd (encPair NS N) N))

theorem choices_poly (k : Nat) : ComputableInPolyTime (choices k) NS (encList NS) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let addHead := cons' (fst (encPair NS N) NS).snd' (snd (encPair NS N) NS)
    have prepend : ComputableInPolyTime (fun p : List Nat × Nat => (choices k (above p.1 p.2)).map (p.2 :: ·))
        (encPair NS N) (encList NS) :=
      mapWithInput (f := fun (p : List Nat × Nat) tail => p.2 :: tail) (ih.comp above_poly) addHead
    exact flatMapWithInput (f := fun (ns : List Nat) n => (choices k (above ns n)).map (n :: ·)) id' prepend

theorem candidates_poly : ComputableInPolyTime candidates C (encList NS) := by
  let names : ComputableInPolyTime (CNF.distinctVars (V := Nat)) C NS :=
    CNF.computableInPolyTime_distinctVars N
  let take (k : Nat) := (choices_poly k).comp names
  exact listAppend' (listAppend' (listAppend' (take 0) (take 1)) (take 2)) (take 3)

private theorem trial_poly : ComputableInPolyTime trial Q O := by
  let fields := (fst C NS).prod sweep_poly
  let left := fst C C
  let right := snd C C
  let shorter := unary_lt' ((length_list R).comp right) ((length_list R).comp left)
  exact ((shorter.ite ((optionSome C).comp right) (const none)).comp fields).of_enc_eq (fun _ => by
    simp only [trial,Function.comp_apply,decide_eq_true_eq])

theorem find_poly : ComputableInPolyTime find C O := findSome_poly candidates_poly trial_poly

private theorem step_poly : ComputableInPolyTime step C C := optionGetDWithInput find_poly id'

def sizeBudget (f : CNF Nat) : Nat :=
  let n := (encCNF f).length
  n * (2 * ((n+3)*(2*n+1)) + 1)

theorem rounds_encoded_bound (f : CNF Nat) (k : Nat) : (encCNF (rounds f k)).length ≤ sizeBudget f := by
  let n := (encCNF f).length
  obtain ⟨count,rows,lits⟩ := rounds_bounds f k
  have size : (rounds f k).length ≤ n := count.trans (length_le_length_encList R f)
  have rowBound (r : Clause Nat) (hr : r ∈ rounds f k) : (R r).length ≤ (n+3)*(2*n+1) := by
    have width : r.length ≤ n+3 := by
      rcases rows r hr with old | short
      · have oldSize : r.length ≤ (C f).length :=
          (length_le_length_encList L r).trans (length_le_encList_of_mem R old)
        exact oldSize.trans (Nat.le_add_right _ 3)
      · omega
    have litBound (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ n := by
      obtain ⟨orig,used,contains⟩ := List.mem_flatten.mp (lits (List.mem_flatten.mpr ⟨r,hr,hl⟩))
      exact (length_le_encList_of_mem L contains).trans (length_le_encList_of_mem R used)
    exact (length_encList_le L r litBound).trans (Nat.mul_le_mul_right (2*n+1) width)
  exact (length_encList_le R (rounds f k) rowBound).trans (Nat.mul_le_mul_right _ size)

private theorem sizeBudget_poly : PolyBounded (fun f => (encCNF f).length) sizeBudget := by
  refine PolyBounded.of_polynomiallyBounded (fun f => (encCNF f).length)
    (bound := fun n => n * (2 * ((n+3)*(2*n+1)) + 1)) ?_
  fun_prop

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly sizeBudget_poly (fun f k _ => rounds_encoded_bound f k)

theorem solve_poly : ComputableInPolyTime solve C (encOption encBool) :=
  Star.solve_poly.comp closure_poly

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic
