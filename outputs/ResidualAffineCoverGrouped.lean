import ResidualAffineCoverPairClosureSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverGuard.Restriction (rank chain rank_zero_iff relative_entailment)
open AffineRelativeBasis (holds_append select select_exact select_length)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (sums sums_represent value_zero)

set_option maxRecDepth 13200
set_option maxHeartbeats 3300000

def basis (base d : Equations) : Option Equations :=
  if XORSAT.solve (d ++ base) then
    let rows := select base d
    if rows.length == 2 then some rows else none
  else none

def prepare (q : Query) : Query :=
  (q.1,q.2.flatMap fun d => (basis q.1 d).toList)

def WellPrepared (s : Query) : Prop :=
  ∀ d ∈ s.2, XORSAT.Satisfiable (d ++ s.1) ∧ rank s.1 d = 2 ∧ d.length = 2

def side (base : Equations) (e : Eqn) : Equations := e :: base

def ProperSide (base : Equations) (e : Eqn) : Prop :=
  XORSAT.Satisfiable (side base e) ∧ ¬ (∀ a : Assignment,base.Holds a → e.Holds a)

def Enclosed (base : Equations) (e : Eqn) (d : Equations) : Prop :=
  ∀ a : Assignment,base.Holds a → d.Holds a → e.Holds a

def Cover (s : Query) (e : Eqn) : Prop :=
  ∀ a : Assignment,s.1.Holds a → e.Holds a → ∃ d ∈ s.2,Enclosed s.1 e d ∧ d.Holds a

def enclosedRows (s : Query) (e : Eqn) : List Equations :=
  s.2.filter fun d => AffineWidthTwo.implies (d ++ s.1,e)

def restrictions (s : Query) (e : Eqn) : Equations :=
  (enclosedRows s e).flatMap (AffineCoverEnvelope.blockNeg (side s.1 e))

def kills (s : Query) (e : Eqn) : Bool :=
  XORSAT.solve (side s.1 e) && !AffineWidthTwo.implies (s.1,e) &&
    !XORSAT.solve (restrictions s e ++ side s.1 e)

def candidates (s : Query) : Equations := (s.2.flatMap fun d => sums (d.take 2)).dedup

def equations (q : Query) : Equations :=
  let s := prepare q
  ((candidates s).filter (kills s)).map AffineWidthTwo.negate

def tighten (q : Query) : Query := (q.1 ++ equations q,q.2)

theorem side_exact (base : Equations) (e : Eqn) (a : Assignment) :
    (side base e).Holds a ↔ e.Holds a ∧ base.Holds a := by
  change AffineSystem.Holds ([e] ++ base) a ↔ _
  rw [holds_append]
  simp [AffineSystem.Holds]

theorem basis_exact {base d rows : Equations} :
    basis base d = some rows ↔
      XORSAT.Satisfiable (d ++ base) ∧ rank base d = 2 ∧ rows = select base d := by
  unfold basis
  by_cases live : XORSAT.solve (d ++ base) = true
  · rw [ite_eq_left live]
    have yes := (XORSAT.solve_eq_true_iff _).mp live
    by_cases atTwo : rank base d = 2
    · simp [rank] at atTwo
      simp [yes,atTwo,eq_comm,rank]
    · have no : ((select base d).length == 2) = false :=
        Bool.eq_false_of_not_eq_true (fun accept => atTwo (beq_iff_eq.mp accept))
      simp [no,yes,atTwo]
  · have no : ¬ XORSAT.Satisfiable (d ++ base) :=
      fun h => live ((XORSAT.solve_eq_true_iff _).mpr h)
    simp [live,no]

theorem prepare_mem {q : Query} {rows : Equations} :
    rows ∈ (prepare q).2 ↔
      ∃ d ∈ q.2,XORSAT.Satisfiable (d ++ q.1) ∧ rank q.1 d = 2 ∧ rows = select q.1 d := by
  simp only [prepare,List.mem_flatMap,Option.mem_toList,basis_exact]

theorem prepare_valid (q : Query) : WellPrepared (prepare q) := by
  intro rows used
  obtain ⟨d,_,live,two,rfl⟩ := prepare_mem.mp used
  have agree (a : Assignment) (on : q.1.Holds a) : (select q.1 d).Holds a ↔ d.Holds a :=
    select_exact q.1 d a on
  have selectedLive : XORSAT.Satisfiable (select q.1 d ++ q.1) := by
    obtain ⟨a,on⟩ := live
    obtain ⟨dOn,baseOn⟩ := (holds_append ..).mp on
    exact ⟨a,(holds_append ..).mpr ⟨(agree a baseOn).mpr dOn,baseOn⟩⟩
  have low := (relative_entailment live (fun a on => (agree a on).mpr)).1
  have high := (relative_entailment selectedLive (fun a on => (agree a on).mp)).1
  change XORSAT.Satisfiable (select q.1 d ++ q.1) ∧ rank q.1 (select q.1 d) = 2 ∧ rank q.1 d = 2
  exact ⟨selectedLive,by omega,two⟩

private theorem proper_rank {base : Equations} {e : Eqn} (proper : ProperSide base e) :
    rank base [e] = 1 := by
  have cap := select_length base [e]
  have nonzero : rank base [e] ≠ 0 := fun zero => proper.2
    (fun a on => ((rank_zero_iff proper.1).mp zero a on) e (by simp))
  change rank base [e] ≤ 1 at cap
  omega

theorem rank_on_enclosed_side {base d : Equations} {e : Eqn}
    (proper : ProperSide base e) (live : XORSAT.Satisfiable (d ++ base))
    (two : rank base d = 2) (enclosed : Enclosed base e d) :
    XORSAT.Satisfiable (d ++ side base e) ∧ rank (side base e) d = 1 := by
  have implies (a : Assignment) (on : (d ++ base).Holds a) : AffineSystem.Holds [e] a := by
    obtain ⟨hit,baseOn⟩ := (holds_append ..).mp on
    simpa [AffineSystem.Holds] using enclosed a baseOn hit
  obtain ⟨a,on⟩ := live
  obtain ⟨dOn,baseOn⟩ := (holds_append ..).mp on
  have sideOn : (side base e).Holds a := (side_exact ..).mpr ⟨enclosed a baseOn dOn,baseOn⟩
  have first : XORSAT.Satisfiable (d ++ side base e) := ⟨a,(holds_append ..).mpr ⟨dOn,sideOn⟩⟩
  have second : XORSAT.Satisfiable ([e] ++ (d ++ base)) :=
    ⟨a,(holds_append ..).mpr ⟨implies a on,on⟩⟩
  have balance := chain (h := [e]) first
  rw [proper_rank proper,two,(rank_zero_iff second).mpr implies] at balance
  change 1 + rank (side base e) d = 2 + 0 at balance
  exact ⟨first,by omega⟩

theorem enclosedRows_exact (s : Query) (e : Eqn) (d : Equations) :
    d ∈ enclosedRows s e ↔ d ∈ s.2 ∧ Enclosed s.1 e d := by
  simp only [enclosedRows,List.mem_filter,AffineWidthTwo.implies_exact,holds_append,Enclosed]
  tauto

theorem restrictions_exact {s : Query} {e : Eqn} (legal : WellPrepared s)
    (proper : ProperSide s.1 e) {a : Assignment} (on : (side s.1 e).Holds a) :
    (restrictions s e).Holds a ↔ ∀ d ∈ enclosedRows s e,¬ d.Holds a := by
  have block (d : Equations) (used : d ∈ enclosedRows s e) :
      (AffineCoverEnvelope.blockNeg (side s.1 e) d).Holds a ↔ ¬ d.Holds a := by
    have ⟨present,enclosed⟩ := (enclosedRows_exact s e d).mp used
    have ⟨_,one⟩ := rank_on_enclosed_side proper (legal d present).1 (legal d present).2.1 enclosed
    exact ⟨AffineCoverEnvelope.blockNeg_complete on one.le,AffineCoverEnvelope.blockNeg_sound on⟩
  constructor
  · intro protects d used
    apply (block d used).mp
    exact fun r hr => protects r (List.mem_flatMap.mpr ⟨d,used,hr⟩)
  · intro avoids r hr
    obtain ⟨d,used,h⟩ := List.mem_flatMap.mp hr
    exact (block d used).mpr (avoids d used) r h

theorem kills_exact {s : Query} (legal : WellPrepared s) (e : Eqn) :
    kills s e = true ↔ ProperSide s.1 e ∧ Cover s e := by
  have check : kills s e = true ↔ ProperSide s.1 e ∧
      ¬ XORSAT.Satisfiable (restrictions s e ++ side s.1 e) := by
    simp only [kills,ProperSide,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      XORSAT.solve_eq_true_iff,AffineWidthTwo.implies_exact]
  rw [check]
  refine and_congr_right fun proper => ?_
  constructor
  · intro impossible a base eOn
    by_contra absent
    have on := (side_exact ..).mpr ⟨eOn,base⟩
    have okay := (restrictions_exact legal proper on).mpr (fun d used hit =>
      let ⟨member,where_⟩ := (enclosedRows_exact s e d).mp used
      absent ⟨d,member,where_,hit⟩)
    exact impossible ⟨a,(holds_append ..).mpr ⟨okay,on⟩⟩
  · rintro covers ⟨a,model⟩
    obtain ⟨okay,on⟩ := (holds_append ..).mp model
    obtain ⟨eOn,base⟩ := (side_exact ..).mp on
    obtain ⟨d,member,where_,hit⟩ := covers a base eOn
    exact (restrictions_exact legal proper on).mp okay d
      ((enclosedRows_exact s e d).mpr ⟨member,where_⟩) hit

end CanonicalResidual.PhaseJoin.AffineCoverGrouped

