import ResidualAffineObservationRankPrivateGroupJointWidth
import ResidualAffineObservationRankPrivateGroupReadingsNative
import ResidualAffinePhaseMaskPentadNative
import Mathlib.Data.Nat.Choose.Basic

/-! Exactly decide whether a width-three group at mass one blocks any exterior
fibre. Only the bounded family of pair-overlap projections is searched. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Satisfiable)
open AffineClauseVolume.BoundedOverlap (pairs pairs_cons fromHead)
open PrivateGroupMass (bill directions locked locked_exact remainder mem_remainder dropGroup)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3200000
set_option maxRecDepth 17500

abbrev Input := (Equations × List Nat) × CNF Nat

theorem group_length_le_bill (width : Nat) (H : Equations) (g : CNF Nat) :
    g.length ≤ bill width H g := by
  induction g with
  | nil => simp [bill]
  | cons c g ih =>
    have pos : 0 < PrivateGroupMass.charge width H c := by
      unfold PrivateGroupMass.charge
      positivity
    simp only [bill,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem pairs_length (g : CNF Nat) : (pairs g).length = g.length.choose 2 := by
  induction g with
  | nil => decide
  | cons c g ih =>
    rw [pairs_cons,List.length_append,ih,List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right]
    simp [fromHead]

theorem compiled_clause_count (F : Equations) (outside : List Nat) (g : CNF Nat)
    (tight : bill 3 (directions F outside) g = 8) :
    (Readings.compile (obstruction F outside g)).2.length ≤ 28 := by
  have small := group_length_le_bill 3 (directions F outside) g
  rw [tight] at small
  have count := Nat.choose_le_choose 2 small
  have bound : Nat.choose 8 2 = 28 := by decide
  rw [← pairs_length,bound] at count
  have filterSize : (Readings.reduced (obstruction F outside g)).length ≤ (pairs g).length := by
    unfold Readings.reduced
    rw [List.length_map]
    exact (List.length_filter_le ..).trans_eq (List.length_map _)
  simpa only [Readings.compile,Readings.assemble,List.length_map] using filterSize.trans count

private def contradictionRow : Eqn := ⟨[],true⟩

private theorem contradiction_never (a : Assignment) : ¬ contradictionRow.Holds a := by
  simp [contradictionRow,AffineEquation.Holds,Bool.zero_eq_false]

private theorem dedup_exact (q : Query) : Satisfiable (q.1,q.2.dedup) ↔ Satisfiable q := by
  unfold Satisfiable
  simp only [CNF.eval_eq_true_iff,List.mem_dedup]

/-- The fixed inclusion-exclusion budget covers every live pair overlap. -/
def smallSAT (q : Query) : Bool :=
  XORSAT.solve q.1 && (SmallCoverage.violationMass 28 ((q.1,q.2.dedup),contradictionRow) != 0)

theorem smallSAT_exact {q : Query} (short : q.2.length ≤ 28)
    (narrow : ∀ c ∈ q.2, c.length ≤ 3) : smallSAT q = true ↔ Satisfiable q := by
  by_cases live : XORSAT.solve q.1 = true
  · obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp live
    have negLive : XORSAT.Satisfiable (AffineWidthTwo.negate contradictionRow :: q.1) :=
      ⟨a,(PairHalf.holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr (contradiction_never a),ha⟩⟩
    have trimLen := q.2.dedup_sublist.length_le.trans short
    have zero := SmallCoverage.violationMass_zero (cap := 28) trimLen
      (fun c hc => narrow c (List.mem_dedup.mp hc)) negLive
    have falls : DenialRank.Entails q.1 q.2.dedup contradictionRow ↔ ¬ Satisfiable (q.1,q.2.dedup) := by
      exact ⟨fun h ⟨b,hb,yes⟩ => contradiction_never b (h b hb yes),
        fun no b hb yes => (no ⟨b,hb,yes⟩).elim⟩
    simp only [smallSAT,live,Bool.true_and,bne_iff_ne]
    change ¬ (SmallCoverage.violationMass 28 ((q.1,q.2.dedup),contradictionRow) = 0) ↔ Satisfiable q
    rw [zero,falls,not_not,dedup_exact]
  · have no : ¬ Satisfiable q := fun ⟨a,ha,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)
    simp [smallSAT,live,no]

def isTight (p : Input) : Bool :=
  (p.2.all fun c => decide (c.length ≤ 3)) &&
    (bill 3 (directions p.1.1 p.1.2) p.2 == 8)

theorem isTight_exact (p : Input) : isTight p = true ↔
    (∀ c ∈ p.2, c.length ≤ 3) ∧ bill 3 (directions p.1.1 p.1.2) p.2 = 8 := by
  simp [isTight,List.all_eq_true]

def blocker (p : Input) : Bool :=
  smallSAT (Readings.compile (obstruction p.1.1 p.1.2 p.2))

theorem blocker_exact {p : Input} (tight : isTight p = true) :
    blocker p = true ↔ ∃ a : Assignment, p.1.1.Holds a ∧ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  obtain ⟨narrow,eq⟩ := (isTight_exact p).mp tight
  exact (smallSAT_exact (compiled_clause_count _ _ _ eq)
    (fun _ h => obstruction_compile_width narrow h)).trans
      ((Readings.compile_exact _).trans (obstruction_sat_exact narrow eq))

/-- A verdict states whether there is a blocked feasible exterior reading.
The width and mass checks are part of the executable entry. -/
def decideBlock (p : Input) : Option Bool := if isTight p then some (blocker p) else none

theorem decideBlock_exact {p : Input} {b : Bool} (hit : decideBlock p = some b) :
    b = true ↔ ∃ a : Assignment, p.1.1.Holds a ∧ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  by_cases tight : isTight p = true
  · have same : blocker p = b := by simpa [decideBlock,tight] using hit
    exact same ▸ blocker_exact tight
  · simp [decideBlock,tight] at hit

theorem decideBlock_total {p : Input} :
    (decideBlock p).isSome = true ↔
      (∀ c ∈ p.2, c.length ≤ 3) ∧ bill 3 (directions p.1.1 p.1.2) p.2 = 8 := by
  rw [← isTight_exact p]
  cases h : isTight p <;> simp [decideBlock,h]

def eligible (q : Query) (g : CNF Nat) : Bool :=
  decideBlock ((q.1,(remainder q.2 g).distinctVars),g) == some false

theorem eligible_exact {q : Query} {g : CNF Nat} :
    eligible q g = true ↔ isTight ((q.1,(remainder q.2 g).distinctVars),g) = true ∧
      ∀ a : Assignment, q.1.Holds a → Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  unfold eligible decideBlock
  split
  · rename_i h
    have law := blocker_exact h
    simp only [h,true_and,beq_iff_eq,Option.some.injEq]
    rw [← Bool.not_eq_true,law]
    push Not
    rfl
  · rename_i h
    simp [h]

theorem drop_exact {q : Query} {g : CNF Nat} (hit : eligible q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group⟩ := eligible_exact.mp hit |>.2 a ha
    obtain ⟨base,same⟩ := (locked_exact ..).mp hb
    refine ⟨b,base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases belongs : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c belongs
    · have inside := mem_remainder.mpr ⟨hc,belongs⟩
      have sameClause : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,inside,l.2,hl⟩))
      exact sameClause.trans ((CNF.eval_eq_true_iff ..).mp old _ inside)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

section Native

open Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev P := encPair (encPair G K) C
private abbrev O := encOption B

theorem smallSAT_poly : ComputableInPolyTime smallSAT Q B := by
  let board := fst G C
  let live := XORSAT.computableInPolyTime_solve.comp board
  let compact := (AutarkyProfile.dedup_poly R).comp (snd G C)
  let count := (SmallCoverage.violationMass_poly 28).comp ((board.prod compact).prod (const contradictionRow))
  exact bool_and' live (bool_not.comp (beq count (const 0)))

theorem isTight_poly : ComputableInPolyTime isTight P B := by
  let widths := allWithInput (test := fun (_ : Input) r => decide (r.length ≤ 3))
    (snd (encPair G K) C) (unary_le' ((length_list L).comp (snd P R)) (const (encOut := U) 3))
  let frame := PrivateGroupMass.directions_poly.comp (fst (encPair G K) C)
  let mass := (PrivateGroupMass.bill_poly 3).comp (frame.prod (snd (encPair G K) C))
  exact bool_and' widths (beq mass (const 8))

theorem blocker_poly : ComputableInPolyTime blocker P B :=
  smallSAT_poly.comp (Readings.compile_poly.comp PrivateGroupProjection.obstruction_poly)

theorem decideBlock_poly : ComputableInPolyTime decideBlock P O :=
  isTight_poly.ite ((optionSome B).comp blocker_poly) (const none)

theorem eligible_poly : ComputableInPolyTime (fun p : Query × CNF Nat => eligible p.1 p.2) QG B := by
  let q := fst Q C
  let g := snd Q C
  let outside := (CNF.computableInPolyTime_distinctVars N).comp (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact beq (decideBlock_poly.comp ((q.fst'.prod outside).prod g)) (const (some false))

end Native

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight

