import ResidualAffineCoverBranchHull
import ResidualTernaryAffineHullSaturationNative
import ResidualAffineCoverTwoCutsNative

namespace CanonicalResidual.PhaseJoin.AffineCoverBranchHull

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineRelativeBasis (select select_exact holds_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis (compact)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (append_select_bounded Scoped compacted_length_le)

set_option maxRecDepth 17000
set_option maxHeartbeats 4000000

abbrev Plan := List Nat × Denials

def plan (q : Query) : Plan := (XORSAT.labels (q.1 ++ q.2.flatten),q.2)

def collect (p : Plan) (h : Equations) : Equations :=
  p.1.flatMap (fun v => report (h,p.2) v)

def advance (p : Plan) (h : Equations) : Equations :=
  select h (collect p h) ++ h

abbrev Bounded (p : Plan) (h : Equations) :=
  Saturation.Bounded (p.1,([] : CNF Nat)) h

def Stable (p : Plan) (h : Equations) : Prop :=
  ∀ a, h.Holds a → (collect p h).Holds a

private theorem original_scope (q : Query) :
    ∀ e ∈ (plan q).2.flatten, e.vars ⊆ (plan q).1 := by
  intro e used v hv
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ used,hv⟩

theorem initial_bounded (q : Query) : Bounded (plan q) (Saturation.initial q.1) := by
  refine ⟨?_,⟨AffineRows.project q.1 [],?_⟩⟩
  · intro e used
    have rowScope := AffineRows.project_board q.1 [] e
      (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist [] _).subset used))
    refine ⟨rowScope.nodup (XORSAT.nodup_labels q.1),fun v hv => ?_⟩
    obtain ⟨r,hr,hm⟩ := XORSAT.mem_labels.mp (rowScope.subset hv)
    exact XORSAT.mem_labels.mpr ⟨r,List.mem_append_left _ hr,hm⟩
  · have formula := AffineRelativeBasis.compact_append [] (AffineRows.project q.1 [])
    simpa only [List.nil_append,Saturation.initial,show compact [] = [] from rfl,List.append_nil]
      using formula

theorem collect_scope {p : Plan} {h : Equations} (fits : Bounded p h)
    (pending : ∀ e ∈ p.2.flatten, e.vars ⊆ p.1) : Scoped p.1 (collect p h) := by
  intro e member
  obtain ⟨v,selected,row⟩ := List.mem_flatMap.mp member
  exact report_scope selected (fun r used => (fits.1 r used).2) pending e row

theorem advance_bounded {p : Plan} {h : Equations} (fits : Bounded p h)
    (pending : ∀ e ∈ p.2.flatten, e.vars ⊆ p.1) : Bounded p (advance p h) :=
  append_select_bounded fits (collect_scope fits pending)

theorem advance_exact (p : Plan) (h : Equations) (a : Assignment) :
    (advance p h).Holds a ↔ h.Holds a ∧ (collect p h).Holds a := by
  rw [advance,holds_append]
  exact ⟨fun ⟨chosen,base⟩ => ⟨base,(select_exact h _ a base).mp chosen⟩,
    fun ⟨base,all⟩ => ⟨(select_exact h _ a base).mpr all,base⟩⟩

theorem advance_models (p : Plan) (h : Equations) (a : Assignment) :
    AffineCoverClosure.Holds (advance p h,p.2) a ↔ AffineCoverClosure.Holds (h,p.2) a := by
  constructor
  · rintro ⟨now,todo⟩
    exact ⟨((advance_exact p h a).mp now).1,todo⟩
  · intro before
    refine ⟨(advance_exact p h a).mpr ⟨before.1,?_⟩,before.2⟩
    intro e used
    obtain ⟨_,_,derived⟩ := List.mem_flatMap.mp used
    exact (report_sound before) e derived

theorem advance_rises {p : Plan} {h : Equations} (strict : advance p h ≠ h) :
    h.length < (advance p h).length := by
  have someRows : select h (collect p h) ≠ [] := fun empty => strict (by simp [advance,empty])
  have many := List.length_pos_iff.mpr someRows
  simp only [advance,List.length_append]
  omega

theorem advance_fixed_iff (p : Plan) (h : Equations) : advance p h = h ↔ Stable p h := by
  constructor
  · intro same a base
    exact ((advance_exact p h a).mp (by simpa only [same] using base)).2
  · intro entails
    have drops (todo : Equations) (sound : ∀ a : Assignment, h.Holds a → todo.Holds a) :
        select h todo = [] := by
      induction todo with
      | nil => rfl
      | cons e es ih =>
        have known := (AffineWidthTwo.implies_exact ([] ++ h) e).mpr fun a base =>
          sound a (by simpa using base) e List.mem_cons_self
        have tail (a : Assignment) (base : h.Holds a) : AffineSystem.Holds es a :=
          fun d used => sound a base d (List.mem_cons_of_mem _ used)
        simpa only [select,List.foldl_cons,AffineRelativeBasis.step,known,ite_true] using ih tail
    simp [advance,drops _ entails]

def rounds (q : Query) (k : Nat) : Equations :=
  (advance (plan q))^[k] (Saturation.initial q.1)

def close (q : Query) : Equations := rounds q ((plan q).1.length+1)

theorem rounds_bounded (q : Query) (k : Nat) : Bounded (plan q) (rounds q k) := by
  induction k with
  | zero => exact initial_bounded q
  | succ k ih =>
    unfold rounds at *
    rw [Function.iterate_succ_apply']
    exact advance_bounded ih (original_scope q)

theorem fixed_after {p : Plan} {h : Equations} (fits : Bounded p h)
    (pending : ∀ e ∈ p.2.flatten, e.vars ⊆ p.1)
    {k : Nat} (enough : p.1.length+1 ≤ h.length+k) :
    advance p ((advance p)^[k] h) = (advance p)^[k] h := by
  induction k generalizing h with
  | zero =>
    change advance p h = h
    by_contra moves
    have strict := advance_rises moves
    have fitsNew := advance_bounded fits pending
    have bound := compacted_length_le fitsNew.1 fitsNew.2
    change (advance p h).length ≤ p.1.length+1 at bound
    omega
  | succ k ih =>
    by_cases fixed : advance p h = h
    · rwa [Function.iterate_fixed fixed]
    · rw [Function.iterate_succ_apply]
      have rises := advance_rises fixed
      exact ih (advance_bounded fits pending) (by omega)

theorem close_fixed (q : Query) : advance (plan q) (close q) = close q :=
  fixed_after (initial_bounded q) (original_scope q) (by omega)

theorem rounds_exact (q : Query) (k : Nat) (a : Assignment) :
    AffineCoverClosure.Holds (rounds q k,q.2) a ↔ AffineCoverClosure.Holds q a := by
  induction k with
  | zero =>
    exact (Saturation.initial_exact q.1 a).and Iff.rfl
  | succ k ih =>
    unfold rounds at *
    rw [Function.iterate_succ_apply']
    exact (advance_models (plan q) _ a).trans ih

theorem close_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (close q,q.2) a ↔ AffineCoverClosure.Holds q a :=
  rounds_exact q _ a

theorem close_common (q : Query) {v : Nat} (candidate : v ∈ (plan q).1)
    (F : Equations) (both : ∀ a, EitherBoard (close q,q.2) v a → F.Holds a) :
    ∀ a, (close q).Holds a → F.Holds a := by
  intro a model
  have covers := (advance_fixed_iff _ _).mp (close_fixed q) a model
  apply report_least _ _ F both a
  intro e used
  exact covers e (List.mem_flatMap.mpr ⟨v,candidate,used⟩)

def run (q : Query) : Option Bool := AffineCoverTwoCuts.ask (close q,q.2)

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ AffineCoverLeaf.SAT q :=
  (AffineCoverTwoCuts.ask_correct (close q,q.2) b hit).trans (exists_congr (close_exact q))

#print axioms initial_bounded
#print axioms advance_bounded
#print axioms advance_models
#print axioms advance_fixed_iff
#print axioms rounds_bounded
#print axioms close_fixed
#print axioms close_exact
#print axioms close_common
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineCoverBranchHull
