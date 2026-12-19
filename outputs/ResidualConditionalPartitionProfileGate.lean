import ResidualConditionalPartitionResidualCompactNative

/-! Decide from the signed block columns whether either phase can reach
the binary solver. A refusal at this check avoids computing a matching. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)

set_option maxRecDepth 9000
set_option maxHeartbeats 2700000

private theorem lacks_both_binary {p : Residual} (left : binary p.1 = false) (right : binary p.2 = false) :
    decideResidual p = none := by
  have no (f : CNF Nat) (wide : binary f = false) : TwoSAT.solve f = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true (wide.symm.trans ((binary_exact f).mpr ((TwoSAT.solve_eq_true_iff f).mp yes).1))
  simp [decideResidual,left,right,no p.1 left,no p.2 right]

def checkedCompactSolveAt (p : Query × Nat) : Option Bool :=
  (Recovery.recoverAt p).bind fun s =>
    if narrowOn s false p.1.2 || narrowOn s true p.1.2 then
      decideResidual (tidyPair (completedImages s (Rectangular.shared s) p.1.2))
    else none

theorem checkedCompactSolveAt_same (p : Query × Nat) : checkedCompactSolveAt p = compactSolveAt p := by
  cases got : Recovery.recoverAt p
  · simp [checkedCompactSolveAt,compactSolveAt,compactAt,partialProjectAt,got]
  · rename_i s
    simp only [checkedCompactSolveAt,compactSolveAt,compactAt,partialProjectAt,got,Option.bind,Option.map]
    split
    · rfl
    · rename_i fail
      have zero := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr fail)
      have valid := Rectangular.shared_partial s
      have wide (b : Bool) (h : narrowOn s b p.1.2 = false) :
          binary (tidy (image s (finishPhase s (Rectangular.shared s) b) b p.1.2)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        exact Bool.false_ne_true (h.symm.trans ((narrowOn_exact (finish_valid valid b) p.1.2).mpr hit))
      exact (lacks_both_binary (wide false zero.1) (wide true zero.2)).symm

theorem checkedCompactSolveAt_exact {p : Query × Nat} {b : Bool}
    (hit : checkedCompactSolveAt p = some b) :
    b = true ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  rw [checkedCompactSolveAt_same] at hit
  exact compactSolveAt_exact hit

theorem three_blocks_no_choice_is_binary {s : Switch}
    (hit : Recovery.recoverAt (threeBlockRaw,0) = some s)
    {b : Bool} {ks : Keys} (ok : PhaseKeys s b ks) :
    binary (tidy (image s ks b threeBlockRaw.2)) = false := by
  let residual : CNF Nat := [[(5,true),(6,true),(7,true)]]
  have projected : tidyPair (completedImages s (Rectangular.shared s) threeBlockRaw.2) =
      (residual,residual) := by
    simpa [compactAt,partialProjectAt,hit,residual] using three_blocks_still_ternary.1
  have stays : binary (tidy (image s (finishPhase s (Rectangular.shared s) b) b threeBlockRaw.2)) = false := by
    cases b
    · have left := congrArg Prod.fst projected
      change tidy (image s (finishPhase s (Rectangular.shared s) false) false threeBlockRaw.2) = residual at left
      rw [left]
      decide +kernel
    · have right := congrArg Prod.snd projected
      change tidy (image s (finishPhase s (Rectangular.shared s) true) true threeBlockRaw.2) = residual at right
      rw [right]
      decide +kernel
  apply Bool.eq_false_iff.mpr
  intro claimed
  have ready := (narrowOn_exact ok threeBlockRaw.2).mpr claimed
  have wrong := (narrowOn_exact (finish_valid (Rectangular.shared_partial s) b) threeBlockRaw.2).mp ready
  exact Bool.false_ne_true (stays.symm.trans wrong)

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Lit := encPair N B
private abbrev RowE := encList Lit
private abbrev C := encCNF
private abbrev R := encPair C C
private abbrev Cells := encList (encPair N (encPair N B))
private abbrev S := encPair N (encPair Cells Cells)
private abbrev TagE := encPair B N
private abbrev BL := encPair TagE B
private abbrev BR := encList BL
private abbrev BC := encList BR
private abbrev W := encPair S C
private abbrev K := encList N
private abbrev P := encPair encQuery N

private theorem blockLiteral_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × Literal Nat => blockLiteral p.1 b p.2) (encPair S Lit) BL := by
  let chart := fst S Lit
  let literal := snd S Lit
  let tag := (tag_poly b).comp (chart.prod literal.fst')
  let stamp := base_on_phase_poly.comp (chart.prod ((const b).prod literal.fst'))
  exact tag.prod (bool_xor.comp (literal.snd'.prod stamp))

private theorem blockTaut_poly :
    ComputableInPolyTime (SignedPropagationSubstitution.tautology : Clause Tag → Bool) BR B := by
  let l := snd BR BL
  exact anyWithInput (test := fun (r : Clause Tag) x => r.contains (PropagationRepair.opposite x))
    id' (contains (fst BR BL) (l.fst'.prod (bool_not.comp l.snd')))

theorem widths_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × CNF Nat => widths p.1 b p.2) W (encList U) := by
  let s := fst S C
  let restricted := CanonicalResidual.TwoTerminal.restrict_poly.comp
    ((snd S C).prod (s.fst'.prod (const b)))
  let tagged := mapWith (blockLiteral_poly b) (fst S RowE) (snd S RowE)
  let rows := (mapWith tagged (fst S C) (snd S C)).comp (s.prod restricted)
  let remaining := (filter (bool_not.comp blockTaut_poly)).comp rows
  let length := (length_list BL).comp (CanonicalResidual.AutarkyProfile.dedup_poly BL)
  exact (map length).comp remaining

theorem narrowOn_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × CNF Nat => narrowOn p.1 b p.2) W B := by
  let values := encList U
  have atMost : ComputableInPolyTime (fun x : Nat => decide (x ≤ 2)) U B :=
    unary_le' id' (const 2)
  exact (allWithInput (test := fun (_ : List Nat) x => decide (x ≤ 2))
    (id' (encIn := values)) (atMost.comp (snd values U))).comp (widths_poly b)

theorem checkedCompactSolveAt_poly : ComputableInPolyTime checkedCompactSolveAt P (encOption B) := by
  let q := (fst P S).fst'
  let s := snd P S
  let pair := s.prod q.snd'
  let checked := (bool_or' (narrowOn_poly false) (narrowOn_poly true)).comp pair
  let plans := s.prod (shared_poly.comp s)
  let residual := completedImages_poly.comp (plans.prod q.snd')
  let clean := (tidy_poly.comp (fst C C)).prod (tidy_poly.comp (snd C C))
  let solve := decideResidual_poly.comp (clean.comp residual)
  let branch := checked.ite solve (const none)
  let run := optionElimWithInput (body := fun (p : Query × Nat) (s : Switch) =>
    if narrowOn s false p.1.2 || narrowOn s true p.1.2 then
      decideResidual (tidyPair (completedImages s (Rectangular.shared s) p.1.2))
    else none) Recovery.recoverAt_poly (const none) branch
  exact run.of_enc_eq (fun p => by cases h : Recovery.recoverAt p <;> simp [checkedCompactSolveAt,h])

end CanonicalResidual.ConditionalPartitionParity.Transversal
