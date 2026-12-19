import ResidualPhaseAffineViewsNative

namespace CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encNames encEqn encSystem)
open TernaryTable (assignment)

def assignStep (xs : List Nat) (r : Definition) : List Nat :=
  if bit r (assignment xs) then r.1 :: xs else xs.filter (· != r.1)

theorem assignStep_exact (xs : List Nat) (r : Definition) :
    assignment (assignStep xs r) = restore r (assignment xs) := by
  funext v
  by_cases same : v = r.1
  · subst v
    cases h : bit r (assignment xs) <;> simp [assignStep,restore,h,assignment]
  · cases h : bit r (assignment xs) <;>
      simp [assignStep,restore,h,assignment,same]

def assignLift (p : List Definition × List Nat) : List Nat := p.1.foldl assignStep p.2

theorem assignLift_exact (defs : List Definition) (xs : List Nat) :
    assignment (assignLift (defs,xs)) = lift defs (assignment xs) := by
  induction defs generalizing xs with
  | nil => rfl
  | cons r rest ih =>
    change assignment (assignLift (rest,assignStep xs r)) = lift rest (restore r (assignment xs))
    rw [ih,assignStep_exact]

def evaluate (p : State × List Nat) : Bool :=
  AffineRows.test p.1.2.1 (assignment p.2) && eval p.1.2.2 (assignment (assignLift (p.1.1,p.2)))

theorem evaluate_exact (s : State) (xs : List Nat) : evaluate (s,xs) = true ↔ Valid s (assignment xs) := by
  simp only [evaluate,Bool.and_eq_true,AffineRows.test_exact,Valid,assignLift_exact]

private theorem sum_poly {α : Type} {enc : α ↪ List Bool} {ns xs : α → List Nat}
    (hn : ComputableInPolyTime ns enc encNames) (hx : ComputableInPolyTime xs enc encNames) :
    ComputableInPolyTime (fun x => ((ns x).map (assignment (xs x))).sum) enc encBool := by
  exact XORSAT.computableInPolyTime_sum.comp (mapToBitsWithInput hn
    (contains (hx.comp (fst enc encNat)) (snd enc encNat)))

private theorem bit_poly : ComputableInPolyTime (fun p : List Nat × Definition => bit p.2 (assignment p.1))
    (encPair encNames encDefinition) encBool := by
  let arg := encPair encNames encDefinition
  let row := snd encNames encDefinition
  let ctx := (fst arg encNat).snd'
  have other := filterWithInput (test := fun (p : List Nat × Definition) v => v != p.2.1)
    (encAffineEquation_vars_polyTime encNat row.snd')
    (bool_not.comp (decide_eq' (snd arg encNat) ctx.fst'))
  exact bool_xor.comp ((encAffineEquation_rhs_polyTime encNat row.snd').prod
    (sum_poly other (fst encNames encDefinition)))

private theorem assignStep_poly : ComputableInPolyTime (fun p : List Nat × Definition => assignStep p.1 p.2)
    (encPair encNames encDefinition) encNames := by
  let arg := encPair encNames encDefinition
  let xs := fst encNames encDefinition
  let name := (snd encNames encDefinition).fst'
  have without := filterWithInput (test := fun (p : List Nat × Definition) v => v != p.2.1) xs
    (bool_not.comp (decide_eq' (snd arg encNat) (name.comp (fst arg encNat))))
  exact bit_poly.ite (cons' name xs) without

private theorem assignStep_size (xs : List Nat) (r : Definition) :
    (encNames (assignStep xs r)).length ≤ (encNames xs).length + (encDefinition r).length := by
  unfold assignStep
  split
  · change ((encList encNat) (r.1 :: xs)).length ≤ ((encList encNat) xs).length + (encDefinition r).length
    rw [encList_cons,List.length_append,length_frame,length_encPair]
    omega
  · exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_right _ _)

private theorem assignLift_poly : ComputableInPolyTime assignLift (encPair encDefinitions encNames) encNames := by
  let arg := encPair encDefinitions encNames
  let defs := fst encDefinitions encNames
  let sample := snd encDefinitions encNames
  let nested := fst (encPair encBool encNames) encDefinition
  exact foldlWith_of_bounded_growth (step := fun _ => assignStep) (const false) defs sample
    (assignStep_poly.comp (nested.snd'.prod (snd (encPair encBool encNames) encDefinition))) defs.polyBounded_length
    (fun p xs r member => by
      have frame := length_encList_sublist encDefinition (List.singleton_sublist.mpr member)
      rw [encList_cons,List.length_append,length_frame,encList_nil,List.length_nil,Nat.add_zero] at frame
      have cap : (encDefinition r).length ≤ (encDefinitions p.1).length := by
        change _ ≤ ((encList encDefinition) p.1).length
        omega
      exact (assignStep_size xs r).trans (Nat.add_le_add_left cap _))

private theorem rows_poly : ComputableInPolyTime (fun p : Equations × List Nat => AffineRows.test p.1 (assignment p.2))
    (encPair encSystem encNames) encBool := by
  let arg := encPair encSystem encNames
  let row := snd arg encEqn
  have left := sum_poly (encAffineEquation_vars_polyTime encNat row) (fst arg encEqn).snd'
  have right := encAffineEquation_rhs_polyTime encNat row
  exact allWithInput (test := fun (p : Equations × List Nat) e => decide (e.Holds (assignment p.2)))
    (fst encSystem encNames) (decide_eq' left right)

theorem evaluate_poly : ComputableInPolyTime evaluate (encPair encState encNames) encBool := by
  let view := fst encState encNames
  let xs := snd encState encNames
  exact bool_and' (rows_poly.comp (view.snd'.fst'.prod xs))
    (Neighbourhood.eval_poly.comp (view.snd'.snd'.prod (assignLift_poly.comp (view.fst'.prod xs))))

end CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.evaluate_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.evaluate_poly
