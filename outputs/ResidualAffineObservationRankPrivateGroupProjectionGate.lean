import ResidualAffineObservationRankPrivateGroupProjection
import ResidualAffineFrameRankOneNative

/-! Discharge the projected obstruction with one XOR query when every live
    projected overlap is affine of relative codimension at most one. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Satisfiable)
open AffineRelativeBasis (holds_append)
open PrivateGroupMass (locked locked_exact directions bill remainder mem_remainder dropGroup)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

def negatePiece (T O : Equations) : Option Eqn :=
  if XORSAT.solve (O ++ T) then
    (AffineFrameRankOne.one (T,O)).map AffineWidthTwo.negate
  else some ⟨[],false⟩

theorem negatePiece_exact {T O : Equations} {e : Eqn}
    (hit : negatePiece T O = some e) {a : Assignment} (base : T.Holds a) :
    e.Holds a ↔ ¬ O.Holds a := by
  cases live : XORSAT.solve (O ++ T) with
  | false =>
    have equal : (⟨[],false⟩ : Eqn) = e := by simpa [negatePiece,live] using hit
    subst e
    have free : ¬ O.Holds a := by
      intro extra
      have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr ⟨extra,base⟩⟩
      rw [live] at yes
      contradiction
    simp [AffineEquation.Holds,Bool.zero_eq_false,free]
  | true =>
    cases answer : AffineFrameRankOne.one (T,O) with
    | none => simp [negatePiece,live,answer] at hit
    | some p =>
      have equal : AffineWidthTwo.negate p = e := by simpa [negatePiece,live,answer] using hit
      subst e
      rw [AffineWidthTwo.negate_exact,← (AffineFrameRankOne.one_spec answer).2 a base]

theorem negatePiece_recognizes (T O : Equations) :
    (negatePiece T O).isSome = true ↔ AffineFrameRankOne.RelativeRankAtMostOne (T,O) := by
  have recog := AffineFrameRankOne.check_recognizes (T,O)
  cases h : XORSAT.solve (O ++ T) <;> simpa [negatePiece,AffineFrameRankOne.check,h] using recog

def tags (p : Problem) : List (Option Eqn) := p.2.map (negatePiece p.1)

def rebuild (xs : List (Option Eqn)) : Equations := xs.map fun x => x.getD ⟨[],false⟩

theorem rebuild_exact {p : Problem} (ready : (tags p).all Option.isSome = true)
    {a : Assignment} (ha : p.1.Holds a) :
    (rebuild (tags p)).Holds a ↔ ∀ O ∈ p.2, ¬ O.Holds a := by
  have recognized (O : Equations) (hO : O ∈ p.2) : ∃ e, negatePiece p.1 O = some e :=
    Option.isSome_iff_exists.mp (List.all_eq_true.mp ready _ (List.mem_map_of_mem hO))
  constructor
  · intro all O hO
    obtain ⟨e,hit⟩ := recognized O hO
    have included : e ∈ rebuild (tags p) := by
      refine List.mem_map.mpr ⟨some e,?_,rfl⟩
      exact hit ▸ List.mem_map_of_mem hO
    exact (negatePiece_exact hit ha).mp (all e included)
  · intro all e he
    obtain ⟨tag,member,rfl⟩ := List.mem_map.mp he
    obtain ⟨O,hO,rfl⟩ := List.mem_map.mp member
    obtain ⟨d,hit⟩ := recognized O hO
    rw [hit,Option.getD_some]
    exact (negatePiece_exact hit ha).mpr (all O hO)

def conclude (p : Problem) (ts : List (Option Eqn)) : Option Bool :=
  if ts.all Option.isSome then some (XORSAT.solve (rebuild ts ++ p.1)) else none

def decideBlock (p : Problem) : Option Bool :=
  if XORSAT.solve p.1 then conclude p (tags p) else some false

theorem decideBlock_exact {p : Problem} {b : Bool} (found : decideBlock p = some b) :
    b = true ↔ HasBlock p := by
  cases consistent : XORSAT.solve p.1 with
  | false =>
    have same : false = b := by simpa [decideBlock,consistent] using found
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,base,_⟩
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩
    rw [consistent] at yes
    contradiction
  | true =>
    by_cases ready : (tags p).all Option.isSome = true
    · have solved : XORSAT.solve (rebuild (tags p) ++ p.1) = b := by
        simpa [decideBlock,consistent,conclude,ready] using found
      rw [← solved,XORSAT.solve_eq_true_iff]
      apply exists_congr
      intro a
      rw [holds_append,Blocks]
      exact ⟨fun ⟨out,base⟩ => ⟨base,(rebuild_exact ready base).mp out⟩,
        fun ⟨base,clean⟩ => ⟨(rebuild_exact ready base).mpr clean,base⟩⟩
    · simp [decideBlock,consistent,conclude,ready] at found

theorem decideBlock_available (p : Problem) :
    (decideBlock p).isSome = true ↔
      ¬ XORSAT.Satisfiable p.1 ∨ ∀ O ∈ p.2, AffineFrameRankOne.RelativeRankAtMostOne (p.1,O) := by
  cases h : XORSAT.solve p.1 with
  | false =>
    have no : ¬ XORSAT.Satisfiable p.1 := by
      intro yes
      have hit := (XORSAT.solve_eq_true_iff _).mpr yes
      rw [h] at hit
      contradiction
    simp [decideBlock,h,no]
  | true =>
    have yes := (XORSAT.solve_eq_true_iff _).mp h
    simp only [decideBlock,h,ite_true,yes,not_true_eq_false,false_or,conclude]
    by_cases all : (tags p).all Option.isSome = true
    · have valid (O : Equations) (hO : O ∈ p.2) : AffineFrameRankOne.RelativeRankAtMostOne (p.1,O) :=
        (negatePiece_recognizes ..).mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hO))
      simp [all]
      exact valid
    · have absent : ¬ ∀ O ∈ p.2, AffineFrameRankOne.RelativeRankAtMostOne (p.1,O) := by
        intro conditions
        apply all
        apply List.all_eq_true.mpr
        intro x hx
        obtain ⟨O,hO,rfl⟩ := List.mem_map.mp hx
        exact (negatePiece_recognizes ..).mpr (conditions O hO)
      simp [all,absent]

def matching (width : Nat) (q : Query) (g : CNF Nat) : Bool :=
  let exterior := (remainder q.2 g).distinctVars
  (bill width (directions q.1 exterior) g == 2^width) &&
    (decideBlock (obstruction q.1 exterior g) == some false)

def eligible (width : Nat) (q : Query) (g : CNF Nat) : Bool :=
  (g.all fun c => decide (c.length ≤ width)) && matching width q g

theorem eligible_lifts {width : Nat} {q : Query} {g : CNF Nat}
    (hit : eligible width q g = true) {a : Assignment} (base : q.1.Holds a) :
    Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  have ready := Bool.and_eq_true_iff.mp hit
  have small (c : Clause Nat) (hc : c ∈ g) : c.length ≤ width :=
    of_decide_eq_true (List.all_eq_true.mp ready.1 c hc)
  obtain ⟨tight,notBlocked⟩ := Bool.and_eq_true_iff.mp ready.2
  have eq : bill width (directions q.1 (remainder q.2 g).distinctVars) g = 2^width :=
    beq_iff_eq.mp tight
  have denied : ¬ HasBlock (obstruction q.1 (remainder q.2 g).distinctVars g) :=
    fun block => Bool.false_ne_true ((decideBlock_exact (beq_iff_eq.mp notBlocked)).mpr block)
  by_contra empty
  exact denied ((obstruction_sat_exact small eq).mpr ⟨a,base,empty⟩)

theorem eligible_exact {width : Nat} {q : Query} {g : CNF Nat} (hit : eligible width q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group⟩ := eligible_lifts hit ha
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

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection

