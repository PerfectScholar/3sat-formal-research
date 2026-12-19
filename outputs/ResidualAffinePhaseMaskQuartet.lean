import ResidualAffinePhaseMaskDenialRankVolume
import ResidualAffinePhaseMaskDenialSpan
import ResidualAffinePhaseMaskFeedback

/-! Recognize a tight four-clause cover of the rejected side of one affine equation. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered Apart Satisfiable bad deny deny_exact extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open PairHalf (holds_cons affine_half)
open DenialRank (RankAtLeast Entails covered_prepend read_world rank_volume sums sums_represent value value_zero)

local notation "rejectedWorlds" => AffineClauseVolume.rejected

def eligible (p : Equations × Row) : Bool :=
  (p.2.length == 3) && XORSAT.solve (deny p.2 ++ p.1) &&
    ((AffineRelativeBasis.select p.1 (deny p.2)).length == 3)

theorem eligible_exact (F : Equations) (c : Row) : eligible (F,c) = true ↔
    c.length = 3 ∧ XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = 3 := by
  simp [eligible,Bool.and_eq_true,beq_iff_eq,XORSAT.solve_eq_true_iff,and_assoc]

def excludes (p : (Equations × Eqn) × Row) : Bool :=
  AffineWidthTwo.implies (deny p.2 ++ p.1.1,AffineWidthTwo.negate p.1.2)

def candidate (p : Query × Eqn) : Bool :=
  XORSAT.solve (p.2 :: p.1.1) && p.1.2.all fun c => excludes ((p.1.1,p.2),c)

theorem candidate_exact (F : Equations) (f : CNF Nat) (e : Eqn) : candidate ((F,f),e) = true ↔
    XORSAT.Satisfiable (e::F) ∧ ∀ c ∈ f, ∀ a : Assignment, F.Holds a → c.eval a = false → ¬ e.Holds a := by
  simp only [candidate,excludes,Bool.and_eq_true,XORSAT.solve_eq_true_iff,List.all_eq_true,
    AffineWidthTwo.implies_exact,holds_append,deny_exact,AffineWidthTwo.negate_exact]
  constructor
  · rintro ⟨live, confined⟩
    exact ⟨live, fun c hc a base fail => confined c hc a ⟨fail,base⟩⟩
  · rintro ⟨live, confined⟩
    exact ⟨live, fun c hc a ⟨fail,base⟩ => confined c hc a base fail⟩

def candidates (c : Row) : Equations := (sums ((deny c).take 3)).map AffineWidthTwo.negate

theorem candidates_count (c : Row) : (candidates c).length ≤ 8 := by
  rw [candidates,List.length_map,DenialRank.sums_count]
  exact Nat.pow_le_pow_right (by decide) (List.length_take_le ..)

def inspectReady (q : Query) : Option Eqn :=
  if (q.2.length == 4) && AffineClauseVolume.partitioned q then
    (candidates (q.2.headD [])).find? (fun e => candidate (q,e))
  else none

def inspect (q : Query) : Option Eqn :=
  if q.2.all (fun c => eligible (q.1,c)) then inspectReady q else none

private theorem sameWeight {s : Finset Nat} {F : Equations} {c : Row} (scope : Covered s F)
    (uses : ∀ l ∈ c, l.1 ∈ s) (positive : 0 < (worlds s F).card) (ready : eligible (F,c) = true) :
    AffineClauseVolume.weight 3 F c = 1 := by
  obtain ⟨len,live,rank⟩ := (eligible_exact F c).mp ready
  have names : Covered s (deny c) := by
    intro e he v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    have same : v = l.1 := by simpa [AffineClauseLearning.pin,AffineClauseVolume.opposite] using hv
    exact same.symm ▸ uses l hl
  have count := rank_volume scope names live
  rw [rank,← DenialRank.bad_eq_worlds] at count
  have result := AffineClauseVolume.weight_exact s 3 F c scope uses len.le
  rw [count] at result
  exact Nat.eq_of_mul_eq_mul_right positive (by simpa using result)

private theorem countWeights {F : Equations} {f : CNF Nat}
    (unit : ∀ c ∈ f, AffineClauseVolume.weight 3 F c = 1) : AffineClauseVolume.totalWeight (F,f) = f.length := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change AffineClauseVolume.weight 3 F c + AffineClauseVolume.totalWeight (F,cs) = cs.length + 1
    rw [unit _ List.mem_cons_self,ih (fun d hd => unit d (List.mem_cons_of_mem _ hd)),Nat.add_comm]

theorem valid_candidate {F : Equations} {f : CNF Nat} {e : Eqn} (count : f.length = 4)
    (ready : ∀ c ∈ f, eligible (F,c) = true) (apart : f.Pairwise (Apart F)) (found : candidate ((F,f),e) = true) :
    ∀ a : Assignment, F.Holds a → (e.Holds a ↔ f.eval a = true) := by
  classical
  let s := (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset
  obtain ⟨board,vars,denials⟩ := DenialRank.scope F f e
  have listed (c : Row) (hc : c ∈ f) (l : Literal Nat) (hl : l ∈ c) : l.1 ∈ s :=
    denials c hc _ (List.mem_map_of_mem hl) _ (by simp [AffineClauseLearning.pin,AffineClauseVolume.opposite])
  obtain ⟨inside,confined⟩ := (candidate_exact F f e).mp found
  have source : XORSAT.Satisfiable F := by
    obtain ⟨a,ha⟩ := inside
    exact ⟨a,((holds_cons ..).mp ha).2⟩
  have positive := Finset.card_pos.mpr ((nonempty_worlds board).mpr source)
  have someClause : f.headD [] ∈ f := by
    cases f with
    | nil => simp at count
    | cons => exact List.mem_cons_self
  have live := ((eligible_exact F _).mp (ready _ someClause)).2.1
  obtain ⟨w,hw⟩ := live
  obtain ⟨denied,base⟩ := (holds_append ..).mp hw
  have outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::F) :=
    ⟨w,(holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr
      (confined _ someClause w base ((deny_exact ..).mp denied)),base⟩⟩
  have inverse : XORSAT.Satisfiable (AffineWidthTwo.negate (AffineWidthTwo.negate e)::F) := by
    cases e with | mk vs b => cases b <;> exact inside
  let away := worlds s (AffineWidthTwo.negate e::F)
  have half : 2 * away.card = (worlds s F).card := affine_half board vars outside inverse
  have total := AffineClauseVolume.total_exact board listed
    (fun c hc => ((eligible_exact F c).mp (ready c hc)).1.le) apart
  rw [countWeights (fun c hc => sameWeight board (listed c hc) positive (ready c hc)),count] at total
  have subset : rejectedWorlds s F f ⊆ away := by
    intro a seen
    obtain ⟨on,fail⟩ := Finset.mem_filter.mp seen
    refine mem_worlds.mpr ((holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr ?_,mem_worlds.mp on⟩)
    obtain ⟨c,hc,no⟩ : ∃ c ∈ f, c.eval (extend s a) = false := by
      by_contra missing
      have full := (CNF.eval_eq_true_iff ..).mpr (fun c hc => Bool.eq_true_of_not_eq_false fun no => missing ⟨c,hc,no⟩)
      exact Bool.false_ne_true (fail.symm.trans full)
    exact confined c hc _ (mem_worlds.mp on) no
  have total' : 4 * (worlds s F).card = 8 * (rejectedWorlds s F f).card := total
  have equal := Finset.eq_of_subset_of_card_le subset (by omega)
  intro a onBoard
  have read : f.eval (extend s (fun v : ↥s => a v)) = f.eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
    simp [extend,listed c hc (v,b) hl]
  have eSide : (fun v : ↥s => a v) ∈ away ↔ ¬ e.Holds a := by
    rw [read_world (covered_prepend (e := AffineWidthTwo.negate e) board vars),holds_cons,AffineWidthTwo.negate_exact]
    simp [onBoard]
  have ordinary : (fun v : ↥s => a v) ∈ rejectedWorlds s F f ↔ f.eval a = false := by
    rw [AffineClauseVolume.rejected,Finset.mem_filter,read_world board,read]
    simp [onBoard]
  rw [equal,eSide] at ordinary
  cases result : f.eval a <;> simp [result] at ordinary ⊢ <;> tauto

theorem inspectReady_exact {q : Query} {e : Eqn} (ready : ∀ c ∈ q.2, eligible (q.1,c) = true)
    (hit : inspectReady q = some e) : ∀ a : Assignment, q.1.Holds a → (e.Holds a ↔ q.2.eval a = true) := by
  by_cases ok : ((q.2.length == 4) && AffineClauseVolume.partitioned q) = true
  · have lookup : (candidates (q.2.headD [])).find? (fun g => candidate (q,g)) = some e := by
      simpa [inspectReady,ok] using hit
    obtain ⟨count,partition⟩ := (Bool.and_eq_true _ _).mp ok
    have succeeds : candidate (q,e) = true := List.find?_some (p := fun g => candidate (q,g)) lookup
    exact valid_candidate (beq_iff_eq.mp count) ready ((AffineClauseVolume.partitioned_exact _).mp partition)
      succeeds
  · simp [inspectReady,ok] at hit

theorem inspect_exact {q : Query} {e : Eqn} (hit : inspect q = some e) :
    ∀ a : Assignment, q.1.Holds a → (e.Holds a ↔ q.2.eval a = true) := by
  by_cases ready : q.2.all (fun c => eligible (q.1,c)) = true
  · exact inspectReady_exact (List.all_eq_true.mp ready) (by simpa [inspect,ready] using hit)
  · simp [inspect,ready] at hit

theorem inspectReady_complete {q : Query} {e : Eqn} (count : q.2.length = 4)
    (ready : ∀ c ∈ q.2, eligible (q.1,c) = true)
    (inside : XORSAT.Satisfiable (e::q.1)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (entails : Entails q.1 q.2 e) : (inspectReady q).isSome = true := by
  have ranks : ∀ c ∈ q.2, RankAtLeast q.1 c (2+1) :=
    fun c hc _ => ((eligible_exact ..).mp (ready c hc)).2.2.ge
  obtain ⟨law,apart⟩ := DenialRank.tight_cover 2 inside outside ranks entails count
  have someClause : q.2.headD [] ∈ q.2 := by
    cases form : q.2 with
    | nil => simp [form] at count
    | cons => exact List.mem_cons_self
  let c := q.2.headD []
  obtain ⟨length,live,_⟩ := (eligible_exact _ _).mp (ready c someClause)
  have inNegative (a : Assignment) (base : q.1.Holds a) (d : (deny c).Holds a) :
      (AffineWidthTwo.negate e).Holds a := by
    apply (AffineWidthTwo.negate_exact ..).mpr
    intro yes
    have full := (law a base).mp yes
    exact Bool.false_ne_true (((deny_exact ..).mp d).symm.trans ((CNF.eval_eq_true_iff ..).mp full c someClause))
  obtain ⟨g,hg,agrees⟩ := sums_represent live inNegative
  let chosen := AffineWidthTwo.negate g
  have listed : chosen ∈ candidates c := by
    unfold candidates
    rw [List.take_of_length_le (by simp [deny,length])]
    exact List.mem_map_of_mem hg
  have same (a : Assignment) (base : q.1.Holds a) : chosen.Holds a ↔ e.Holds a := by
    rw [show chosen = AffineWidthTwo.negate g from rfl,AffineWidthTwo.negate_exact,← value_zero,agrees a base,
      value_zero,AffineWidthTwo.negate_exact]
    exact not_not
  have check : candidate (q,chosen) = true := by
    apply (candidate_exact _ _ _).mpr
    constructor
    · obtain ⟨a,ha⟩ := inside
      obtain ⟨good,base⟩ := (holds_cons ..).mp ha
      exact ⟨a,(holds_cons ..).mpr ⟨(same a base).mpr good,base⟩⟩
    · intro r hr a base denied yes
      have all := (law a base).mp ((same a base).mp yes)
      exact Bool.false_ne_true (denied.symm.trans ((CNF.eval_eq_true_iff ..).mp all r hr))
  have picked : ((candidates c).find? (fun e => candidate (q,e))).isSome = true := by
    cases result : (candidates c).find? (fun e => candidate (q,e)) with
    | none =>
      have missed := List.find?_eq_none.mp result chosen listed
      simp [check] at missed
    | some => rfl
  simpa [inspectReady,count,(AffineClauseVolume.partitioned_exact _).mpr apart,c] using picked

theorem inspect_complete {q : Query} {e : Eqn} (count : q.2.length = 4)
    (ready : ∀ c ∈ q.2, eligible (q.1,c) = true)
    (inside : XORSAT.Satisfiable (e::q.1)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (entails : Entails q.1 q.2 e) : (inspect q).isSome = true := by
  simpa [inspect,List.all_eq_true.mpr ready] using inspectReady_complete count ready inside outside entails

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet
