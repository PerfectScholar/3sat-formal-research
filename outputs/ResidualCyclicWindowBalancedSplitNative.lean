import ResidualCyclicWindowBalancedSplit

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces_poly)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (decideWithPolyBudget decideWithPolyBudget_poly)

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev F := encList C
abbrev encPhase : Phase ↪ List Bool := encOption F
abbrev encPlan : Plan ↪ List Bool := encPair encPhase encPhase
abbrev encSplitStep : (Option Bool ⊕ Plan) ↪ List Bool := encSum (encOption B) encPlan

theorem numVars_poly : ComputableInPolyTime (CNF.numVars : Formula → Nat) C U := by
  exact ((length_list N).comp (CNF.computableInPolyTime_distinctVars N)).of_enc_eq
    (fun f => by rw [Function.comp_apply,CNF.length_distinctVars])

theorem phase_poly : ComputableInPolyTime phase C encPhase := by
  let parts := (map (snd (encList N) C)).comp pieces_poly
  exact Probe.emptyRow_poly.ite (const none) ((optionSome F).comp parts)

theorem atPivot_poly : ComputableInPolyTime (fun p : Formula × Nat => atPivot p.1 p.2)
    (encPair C N) encPlan :=
  (phase_poly.comp (Probe.restrictAt_poly false)).prod (phase_poly.comp (Probe.restrictAt_poly true))

theorem children_poly : ComputableInPolyTime children encPlan F := by
  let l := optionGetDWithInput (fst encPhase encPhase) (const ([] : List Formula))
  let r := optionGetDWithInput (snd encPhase encPhase) (const ([] : List Formula))
  exact listAppend' l r

private theorem candidate_poly : ComputableInPolyTime (fun p : Formula × Nat => candidate p.1 p.2)
    (encPair C N) (encOption encPlan) := by
  let W := encPair C encPlan
  let fs := fst W C
  let g := snd W C
  let half := (unary_div_const 2).comp (numVars_poly.comp fs.fst')
  let count := numVars_poly.comp g
  let check := allWithInput (test := fun (p : Formula × Plan) g => decide (g.numVars ≤ p.1.numVars/2))
    (children_poly.comp (snd C encPlan)) (unary_le' count half)
  let picked := (optionSome encPlan).comp (snd C encPlan)
  exact (check.ite picked (const none)).comp ((fst C N).prod atPivot_poly)

theorem locate_poly : ComputableInPolyTime locate C (encOption encPlan) := by
  let O := encOption encPlan
  let L := encList O
  have all := mapWithInput (f := candidate) (CNF.computableInPolyTime_distinctVars N) candidate_poly
  have found := findWithInput (test := fun (_ : List (Option Plan)) p => p.isSome)
    (id' (encIn := L)) (optionIsSome (snd L O))
  have first := optionElimWithInput (body := fun (_ : List (Option Plan)) p => p)
    found (const (none : Option Plan)) (snd L O)
  have collapse (xs : List (Option Plan)) :
      (xs.find? Option.isSome).elim none id = xs.findSome? id := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [List.find?,List.findSome?,ih]
  exact (first.comp all).of_enc_eq (fun f => by
    change O (locate f) = O (((f.distinctVars.map (candidate f)).find? Option.isSome).elim none id)
    rw [collapse,List.findSome?_map]
    rfl)

theorem step_poly (d : Nat) : ComputableInPolyTime (step d) C encSplitStep := by
  let O := encOption B
  let left := sumInl O encPlan
  let right := sumInr O encPlan
  let selected := (optionMapWithInput (f := fun (_ : Formula) (p : Plan) => Sum.inr p)
    locate_poly (right.comp (snd C encPlan)))
  let new := optionGetDWithInput selected (const (Sum.inl (none : Option Bool)))
  have terminal := left.comp ((optionSome B).comp (snd C B))
  exact (optionElimWithInput (body := fun (_ : Formula) b => Sum.inl (some b))
    (decideWithPolyBudget_poly d) new terminal).of_enc_eq (fun f => by
      unfold step
      cases old : decideWithPolyBudget d f with
      | some _ => rfl
      | none => cases locate f <;> rfl)

#print axioms phase_poly
#print axioms atPivot_poly
#print axioms locate_poly
#print axioms step_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit
