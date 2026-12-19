import ResidualTernaryAffineHullSaturation

/-! The rank-bounded closure has a uniform binary bit-time bound. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)
open Cslib

private abbrev N := encList encNat
private abbrev E := encSystem
private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev P := encPair N F
private abbrev Q := encPair E F
private abbrev R := encPair C C

private theorem scopeNames_poly : ComputableInPolyTime scopeNames Q N := by
  have labels := PhaseJoin.AffineRows.labels_poly.comp (fst E F)
  have source := (CNF.computableInPolyTime_distinctVars encNat).comp (snd E F)
  have names : ComputableInPolyTime namesFor Q N := listAppend' labels source
  unfold scopeNames
  fun_prop

theorem plan_poly : ComputableInPolyTime plan Q P := scopeNames_poly.prod (snd E F)

set_option maxHeartbeats 750000 in
theorem initial_poly : ComputableInPolyTime initial E E := by
  let normalize := PhaseJoin.AffineRows.project_poly.comp' (encMid := encPair E N)
    ((id' (encIn := E)).prod (const []))
  let pick := AffineRelativeBasis.select_poly.comp' (encMid := encPair E E)
    ((const (encOut := E) ([] : Equations)).prod normalize)
  exact pick.of_enc_eq fun _ => rfl

set_option maxHeartbeats 750000 in
theorem summaries_poly :
    ComputableInPolyTime (fun p : Plan × Equations => summaries p.1 p.2) (encPair P E) E := by
  let D := encPair P E
  let data := fst D R
  let cell := data.snd'.prod (snd D R)
  let pair := pairSummary_poly.comp ((data.fst'.fst').prod cell)
  exact flatMapWithInput (f := fun (p : Plan × Equations) rs => pairSummary p.1.1 (p.2,rs))
    (pairs_poly.comp (fst P E).snd') pair

set_option maxHeartbeats 750000 in
theorem advance_poly :
    ComputableInPolyTime (fun p : Plan × Equations => advance p.1 p.2) (encPair P E) E := by
  let base := snd P E
  let chosen := AffineRelativeBasis.select_poly.comp' (encMid := encPair E E)
    (base.prod summaries_poly)
  exact listAppend' chosen base

def bitBudget (w : Nat) : Nat := (w+1)*(2*(2*(w*(2*w+1))+2)+1)

theorem board_bit_bound {p : Plan} {g : Equations} (h : Bounded p g) :
    (E g).length ≤ bitBudget (N p.1).length := by
  let w := (N p.1).length
  have n : p.1.length ≤ w := length_le_length_encList encNat p.1
  have rowSize (e : Eqn) (he : e ∈ g) : (encEqn e).length ≤ 2*(w*(2*w+1))+2 := by
    obtain ⟨distinct,scope⟩ := h.1 e he
    have width : e.vars.length ≤ w := (distinct.length_le_of_subset scope).trans n
    have one (v : Nat) (used : v ∈ e.vars) : (encNat v).length ≤ w :=
      length_le_encList_of_mem encNat (scope used)
    have names := (length_encList_le encNat e.vars one).trans (Nat.mul_le_mul_right (2*w+1) width)
    rw [encEqn,encAffineEquation_apply,length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  have rows : g.length ≤ w+1 := (compacted_length_le h.1 h.2).trans (Nat.succ_le_succ n)
  exact (PhaseJoin.SharedXORFactors.framed_list_bound encEqn _ _ rowSize).trans (Nat.mul_le_mul_right _ rows)

theorem budget_poly : ComputableInPolyTime budget Q encUnary := by
  let n := (length_list encNat).comp scopeNames_poly
  let init := (length_list encEqn).comp (initial_poly.comp (fst E F))
  exact unary_sub' (unary_add' n (const 1)) init

set_option maxHeartbeats 1200000 in
theorem close_poly : ComputableInPolyTime close Q E := by
  let w := scopeNames_poly.polyBounded_length
  let names := w.mul (((PolyBounded.const 2).mul w).add (.const 1))
  let row := ((PolyBounded.const 2).mul names).add (.const 2)
  have cap : PolyBounded (fun q : Context => (Q q).length) (fun q => bitBudget (N (scopeNames q)).length) :=
    (w.add (.const 1)).mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (par := plan) (step := advance) plan_poly budget_poly
    (initial_poly.comp (fst E F)) advance_poly cap
    (fun q i _ => board_bit_bound (iteration_bounded (initial_bounded q) i))

theorem reject_poly : ComputableInPolyTime reject Q encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp close_poly)

set_option maxHeartbeats 800000 in
theorem runChecked_poly : ComputableInPolyTime runChecked F (encOption encBool) := by
  let setup := seed_poly.prod (id' (encIn := F))
  let refined := close_poly.comp' (encMid := Q) setup
  let code := finish_poly.comp' (encMid := encPair F E) ((id' (encIn := F)).prod refined)
  exact code.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 800000 in
theorem run_poly : ComputableInPolyTime run F (encOption encBool) := by
  let code := runChecked_poly.comp' (encMid := F)
    BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_poly
  exact code.of_enc_eq (fun _ => rfl)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
