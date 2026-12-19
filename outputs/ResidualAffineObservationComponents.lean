import ResidualAffineObservationRank
import ResidualAffinePhaseMaskJointFactors
import ResidualAffineClauseBatch

/-! Discard affine-invisible clause material before detecting independent factors. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Components

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Satisfiable opposite)
open AffineClauseLearning (pin pin_exact)
open Cofactor (Assignment)
open TwoTerminal (Names)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open ClosedComponentSqueeze (assignments assignments_count)

set_option maxHeartbeats 1850000
set_option maxRecDepth 11000

def requests (f : CNF Nat) : Equations := (f.flatten.map (pin ∘ opposite)).dedup

def falseFacts (q : Query) : Equations :=
  let es := requests q.2
  AffineClauseBatch.selected (es,(AffineSharedElimination.run (q.1,es)).2)

private theorem selected_exact (F es : Equations) (e : Eqn) :
    e ∈ AffineClauseBatch.selected (es,(AffineSharedElimination.run (F,es)).2) ↔
      e ∈ es ∧ ∀ a, F.Holds a → e.Holds a := by
  constructor
  · intro seen
    obtain ⟨⟨r,b⟩,used,same⟩ := List.mem_map.mp seen
    obtain ⟨slot,hb⟩ := List.mem_filter.mp used
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp slot
    obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp atI
    change r = e at same
    change b = true at hb
    subst r b
    obtain ⟨g,equal,forces⟩ := (AffineSharedElimination.run_replies (F,es) i).mp right
    have eg := Option.some.inj (left.symm.trans equal)
    subst g
    exact ⟨List.mem_of_getElem? left,forces⟩
  · rintro ⟨used,forces⟩
    obtain ⟨i,left⟩ := List.mem_iff_getElem?.mp used
    have right := (AffineSharedElimination.run_replies (F,es) i).mpr ⟨e,left,forces⟩
    exact List.mem_map.mpr ⟨(e,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨left,right⟩),rfl⟩,rfl⟩

theorem falseFacts_exact {q : Query} {r : Clause Nat} (hr : r ∈ q.2) {l : Literal Nat} (hl : l ∈ r) :
    pin (opposite l) ∈ falseFacts q ↔ ∀ a, q.1.Holds a → l.eval a = false := by
  unfold falseFacts
  simp only
  rw [selected_exact,and_iff_right]
  · apply forall_congr'
    intro a
    apply imp_congr_right
    intro _
    rw [pin_exact,Literal.eval_eq_true_iff,AffineClauseVolume.literal_false]
    rfl
  · exact List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_flatten.mpr ⟨r,hr,hl⟩))

def stripDead (facts : Equations) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => !facts.contains (pin (opposite l))

def liveBody (q : Query) : CNF Nat := q.2.map (stripDead (falseFacts q))

def tidy (q : Query) : Query :=
  (q.1,AffineClauseBatch.trim (q.1,liveBody q))

theorem liveBody_exact (q : Query) (a : Assignment) (base : q.1.Holds a) :
    (liveBody q).eval a = q.2.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [liveBody,List.forall_mem_map]
  apply forall₂_congr
  intro r hr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,yes⟩
    exact ⟨l,(List.mem_filter.mp used).1,yes⟩
  · rintro ⟨l,used,yes⟩
    have loose : pin (opposite l) ∉ falseFacts q := by
      intro has
      have falseBit := (falseFacts_exact hr used).mp has a base
      exact Bool.false_ne_true (falseBit.symm.trans ((Literal.eval_eq_true_iff ..).mpr yes))
    exact ⟨l,List.mem_filter.mpr ⟨used,by simp [loose]⟩,yes⟩

theorem tidy_eval (q : Query) (a : Assignment) (base : q.1.Holds a) : (tidy q).2.eval a = q.2.eval a :=
  by
    change (AffineClauseBatch.trim (q.1,liveBody q)).eval a = _
    rw [AffineClauseBatch.trim_eq,Bool.eq_iff_iff]
    exact (AffineAbsorption.retain_exact (q.1,liveBody q) a base).trans
      (by rw [liveBody_exact q a base])

theorem tidy_sat (q : Query) : Satisfiable (tidy q) ↔ Satisfiable q :=
  exists_congr fun a => and_congr_right fun on => by rw [tidy_eval q a on]

theorem tidy_literal_live {q : Query} {r : Clause Nat} (hr : r ∈ (tidy q).2)
    {l : Literal Nat} (hl : l ∈ r) : ∃ a, q.1.Holds a ∧ l.eval a = true := by
  have present := (List.mem_filter.mp hr).1
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp present
  obtain ⟨old,keep⟩ := List.mem_filter.mp hl
  have missing : pin (opposite l) ∉ falseFacts q := by simpa using keep
  by_contra no
  apply missing
  refine (falseFacts_exact hs old).mpr fun a ha => Bool.eq_false_iff.mpr fun on => no ⟨a,ha,on⟩

theorem tidy_clause_fails {q : Query} {r : Clause Nat} (hr : r ∈ (tidy q).2) :
    ∃ a, q.1.Holds a ∧ r.eval a = false := by
  have liveRow : r ∈ AffineAbsorption.retain (q.1,liveBody q) := by
    simpa only [tidy,AffineClauseBatch.trim_eq] using hr
  have hf := (List.mem_filter.mp liveRow).2
  by_contra no
  have taut : ConsequenceClosure.affineImplies q.1 r = true := by
    apply (AffineAbsorption.affineImplies_exact ..).mpr
    intro a ha
    cases h : r.eval a with
    | false => exact (no ⟨a,ha,h⟩).elim
    | true => rfl
  simp [taut] at hf

def RowMerges (F : Equations) (cut : Names) (r : Clause Nat) : Prop :=
  ∀ a b : Assignment, F.Holds a → F.Holds b → r.eval a = true → r.eval b = true →
    r.eval (merge cut a b) = true

/-- After removing dead literals and entailed clauses, a single retained clause crosses a
    parity-independent cut exactly when a pair of its models cannot be glued across that cut. -/
theorem row_merge_iff {q : Query} {cut : Names} (indep : Independent q.1 cut)
    {r : Clause Nat} (hr : r ∈ (tidy q).2) :
    RowMerges q.1 cut r ↔ Readout.Localizes (r.map Prod.fst) cut := by
  constructor
  · intro join v hv w hw vin
    by_contra wout
    obtain ⟨l,hl,left⟩ := List.mem_map.mp hv
    obtain ⟨k,hk,right⟩ := List.mem_map.mp hw
    have lIn : l.1 ∈ cut := left ▸ vin
    have kOut : k.1 ∉ cut := right ▸ wout
    obtain ⟨a,ha,no⟩ := tidy_clause_fails hr
    obtain ⟨b,hb,lOn⟩ := tidy_literal_live hr hl
    obtain ⟨c,hc,kOn⟩ := tidy_literal_live hr hk
    let u := merge cut a b
    let z := merge cut c a
    have uSat : r.eval u = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨l,hl,by simpa [u,merge,Literal.eval,lIn] using lOn⟩
    have zSat : r.eval z = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨k,hk,by simpa [z,merge,Literal.eval,kOut] using kOn⟩
    have test := join u z (independent_merge indep a b ha hb) (independent_merge indep c a hc ha) uSat zSat
    have glue : merge cut u z = a := by
      funext x
      by_cases h : x ∈ cut <;> simp [merge,u,z,h]
    rw [glue,no] at test
    contradiction
  · intro localizes a b _ _ ha hb
    by_cases hit : ∃ v ∈ r.map Prod.fst, v ∈ cut
    · obtain ⟨v,hv,on⟩ := hit
      have eval : r.eval (merge cut a b) = r.eval b := Clause.eval_congr fun l hl => by
        have yes := localizes v hv l.1 (List.mem_map_of_mem hl) on
        simp [merge,yes]
      exact eval.trans hb
    · have eval : r.eval (merge cut a b) = r.eval a := Clause.eval_congr fun l hl => by
        have no : l.1 ∉ cut := fun used => hit ⟨l.1,List.mem_map_of_mem hl,used⟩
        simp [merge,no]
      exact eval.trans ha

theorem finest {q : Query} (live : XORSAT.Satisfiable q.1) {cut group : Names}
    (indep : Independent q.1 cut)
    (rowwise : ∀ r ∈ (tidy q).2, RowMerges q.1 cut r)
    (listed : group ∈ Joint.groups (Joint.normalized (tidy q)))
    {v : Nat} (inside : v ∈ group) (same : v ∈ cut) : group ⊆ cut :=
  Joint.groups_finest (tidy q) live
    (fun r hr => (row_merge_iff indep hr).mp (rowwise r hr)) indep listed inside same

def pieces (q : Query) : List Query := Joint.packets (tidy q)

theorem pieces_sat (q : Query) : Satisfiable q ↔ ∀ p ∈ pieces q,Satisfiable p :=
  (tidy_sat q).symm.trans (Joint.packets_sat (tidy q))

open CanonicalResidual.PinSummary.ExteriorScope

def solve (cap : Nat) (q : Query) : Option Bool :=
  GuardFactor.collect ((pieces q).map (AffineObservationRank.solve cap))

theorem solve_exact {cap : Nat} {q : Query} {b : Bool} (hit : solve cap q = some b) :
    b = true ↔ Satisfiable q := by
  let rs := (pieces q).map (AffineObservationRank.solve cap)
  by_cases kill : rs.any (· == some false) = true
  · have eq : false = b := by simpa [solve,GuardFactor.collect,rs,kill] using hit
    subst b
    obtain ⟨_,listed,bad⟩ := List.any_eq_true.mp kill
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    exact iff_of_false Bool.false_ne_true fun yes =>
      Bool.false_ne_true ((AffineObservationRank.solve_exact (beq_iff_eq.mp bad)).mpr ((pieces_sat q).mp yes p used))
  · by_cases yes : rs.all (· == some true) = true
    · have eq : true = b := by simpa [solve,GuardFactor.collect,rs,kill,yes] using hit
      subst b
      refine iff_of_true rfl ((pieces_sat q).mpr fun p used => ?_)
      have ready := beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem used))
      exact (AffineObservationRank.solve_exact ready).mp rfl
    · simp [solve,GuardFactor.collect,rs,kill,yes] at hit

theorem solve_available {cap : Nat} {q : Query}
    (small : ∀ p ∈ pieces q, (coordinates p).length ≤ cap) : (solve cap q).isSome = true := by
  let rs := (pieces q).map (AffineObservationRank.solve cap)
  by_cases kill : rs.any (· == some false) = true
  · simp [solve,GuardFactor.collect,rs,kill]
  · have yes : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      have available := AffineObservationRank.solve_available.mpr (small p hp)
      cases got : AffineObservationRank.solve cap p with
      | none => simp [got] at available
      | some b =>
        cases b
        · exact (kill (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hp,by simp [got]⟩)).elim
        · rfl
    simp [solve,GuardFactor.collect,rs,kill,yes]

theorem passes_sum {cap : Nat} {q : Query} (small : ∀ p ∈ pieces q, (coordinates p).length ≤ cap) :
    ((pieces q).map fun p => (assignments cap (coordinates p)).length).sum =
      ((pieces q).map fun p => 2^(coordinates p).length).sum := by
  exact congrArg List.sum (List.map_congr_left (fun p hp => assignments_count (small p hp)))

theorem passes_bound {cap : Nat} {q : Query} (small : ∀ p ∈ pieces q, (coordinates p).length ≤ cap) :
    ((pieces q).map fun p => (assignments cap (coordinates p)).length).sum ≤
      (pieces q).length * 2^cap := by
  rw [passes_sum small]
  have bound (ps : List Query) (sub : ps ⊆ pieces q) :
      (ps.map fun p => 2^(coordinates p).length).sum ≤ ps.length * 2^cap := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      simpa only [Nat.add_comm] using Nat.add_le_add
        (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (small p (sub List.mem_cons_self)))
        (ih fun x hx => sub (List.mem_cons_of_mem _ hx))
  exact bound (pieces q) (List.Subset.refl _)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Components
