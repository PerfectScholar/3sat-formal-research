import ResidualGuardedParityDelayedFactoredCode
import ResidualGuardedParityDelayedFactoredSize

/-! Realize a coupled relation at an actual cut of delayed reads. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling

open Cofactor (Assignment)
open OrderLower (leftName rightName)
open AffineLower (good)

abbrev Literal := Nat × Bool

inductive Clause where
  | pair (p q : Literal)
  | triple (p q r : Literal)

private def seen (a : Assignment) (p : Literal) : Bool := a p.1 == p.2

private def hits (a : Assignment) : Clause → Bool
  | .pair p q => seen a p || seen a q
  | .triple p q r => seen a p || seen a q || seen a r

private def emit (p : Literal) (last : Bool) : Event := (false,p.1,false,last,p.2)

private def emitClause : Clause → List Event
  | .pair p q => [emit p false,emit q true]
  | .triple p q r => [emit p false,emit q false,emit r true]

private def copyChecks (p q : Nat) : List Clause :=
  [.pair (p,false) (q,true),.pair (p,true) (q,false)]

private def pairChecks (p q r : Nat) : List Clause :=
  [.triple (p,true) (q,true) (r,false),
   .triple (p,true) (q,false) (r,true),
   .triple (p,false) (q,true) (r,true),
   .triple (p,false) (q,false) (r,false)]

def clauses (n : Nat) : List Clause :=
  (List.finRange n).map (fun i => .pair (leftName i,true) (rightName i,true)) ++
  (List.finRange (width n)).flatMap (fun i : Fin (width n) => copyChecks i (copyName i)) ++
  (List.finRange (width n)).flatMap (fun i : Fin (width n) =>
    (List.finRange (width n)).flatMap (fun j : Fin (width n) => pairChecks i j (pairName i j)))

private theorem copyChecks_exact (a : Assignment) (p q : Nat) :
    (copyChecks p q).all (hits a) = true ↔ a q = a p := by
  cases hp : a p <;> cases hq : a q <;> simp [copyChecks,hits,seen,hp,hq]

private theorem pairChecks_exact (a : Assignment) (p q r : Nat) :
    (pairChecks p q r).all (hits a) = true ↔ a r = a p + a q := by
  cases hp : a p <;> cases hq : a q <;> cases hr : a r <;>
    simp [pairChecks,hits,seen,hp,hq,show false + false = false from rfl,
      show false + true = true from rfl,show true + false = true from rfl,
      show true + true = false from rfl] <;> assumption

private theorem all_fin (m : Nat) (p : Fin m → Bool) :
    (List.finRange m).all p = true ↔ ∀ i, p i = true := by
  simp only [List.all_eq_true,List.mem_finRange,forall_true_left]

theorem clauses_exact (n : Nat) (a : Assignment) :
    (clauses n).all (hits a) = true ↔ Target n a := by
  simp only [clauses,List.all_append,Bool.and_eq_true_iff,List.all_map,List.all_flatMap,all_fin,
    Function.comp_apply,copyChecks_exact,pairChecks_exact]
  simp only [Target,hits,seen,beq_true,and_assoc]

private theorem clause_history (c : Clause) (a : Assignment) (ok : Bool) :
    history (emitClause c) a ((ok,false),start) = ((ok && hits a c,false),start) := by
  cases c <;> rfl

private theorem clauses_history (cs : List Clause) (a : Assignment) (ok : Bool) :
    history (cs.flatMap emitClause) a ((ok,false),start) =
      ((ok && cs.all (hits a),false),start) := by
  induction cs generalizing ok with
  | nil => simp [history]
  | cons c cs ih =>
    simp only [List.flatMap_cons,history,List.foldl_append]
    change history (cs.flatMap emitClause) a (history (emitClause c) a ((ok,false),start)) = _
    rw [clause_history,ih]
    simp [Bool.and_assoc]

def pre (n : Nat) : List Event := (clauses n).flatMap emitClause

def post (n : Nat) : List Event := (pre n).reverse.map fun e => (true,e.2)

theorem history_exact (n : Nat) (a : Assignment) : history (pre n) a = good ↔ Target n a := by
  change history ((clauses n).flatMap emitClause) a ((true,false),start) = good ↔ _
  rw [clauses_history,← clauses_exact n a]
  simp [good]

private theorem kept {n v : Nat} (used : v ∈ names (pre n)) : v ∈ pending (pre n) (post n) := by
  refine mem_pending.mpr ⟨used,?_⟩
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  exact List.mem_map.mpr ⟨(true,e.2),List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩,rfl⟩

theorem accepted_at_cut (n : Nat) (a : Assignment) :
    (∃ b, history (pre n) b = good ∧ ∀ v ∈ pending (pre n) (post n), b v = a v) ↔ Target n a := by
  rw [← history_exact n a]
  constructor
  · rintro ⟨b,hit,agree⟩
    exact (history_agrees (pre n) b a _ (fun v hv => agree v (kept hv))).symm.trans hit
  · exact fun h => ⟨a,h,fun _ _ => rfl⟩

private theorem flat_length {α β : Type} (f : α → List β) (k : Nat) (xs : List α)
    (all : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatMap_cons,List.length_append,all x List.mem_cons_self,ih (fun y h => all y (List.mem_cons_of_mem _ h))]
    simp [Nat.add_mul,Nat.add_comm]

theorem schedule_lengths (n : Nat) :
    (pre n).length = 2*n + 4*(width n) + 12*(width n)^2 ∧ (post n).length = (pre n).length := by
  have left : (((List.finRange n).map (fun i => Clause.pair (leftName i,true) (rightName i,true))).flatMap emitClause).length =
      n*2 := by
    rw [flat_length emitClause 2]
    · simp
    · intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      rfl
  have mid : (((List.finRange (width n)).flatMap (fun i : Fin (width n) => copyChecks i (copyName i))).flatMap emitClause).length =
      width n*4 := by
    rw [List.flatMap_assoc,flat_length _ 4]
    · simp
    · intros
      rfl
  have tail :
      (((List.finRange (width n)).flatMap (fun i : Fin (width n) =>
        (List.finRange (width n)).flatMap (fun j : Fin (width n) => pairChecks i j (pairName i j)))).flatMap emitClause).length =
        width n*(width n*12) := by
    rw [List.flatMap_assoc,flat_length _ (width n*12)]
    · simp
    · intro i _
      rw [List.flatMap_assoc,flat_length _ 12]
      · simp
      · intros
        rfl
  constructor
  · simp only [pre,clauses,List.flatMap_append,List.length_append,left,mid,tail]
    ring
  · simp [post]

theorem schedule_labels (n : Nat) : ∀ e ∈ pre n ++ post n, e.2.1 < labelBound n := by
  have left (i : Fin n) : leftName i < labelBound n := origin_lt_bound (origin_pair_bounds i).1
  have right (i : Fin n) : rightName i < labelBound n := origin_lt_bound (origin_pair_bounds i).2
  have base (i : Fin (width n)) : i.val < labelBound n := origin_lt_bound i.isLt
  have small : ∀ e ∈ pre n, e.2.1 < labelBound n := by
    intro e he
    obtain ⟨c,inClause,read⟩ := List.mem_flatMap.mp he
    simp only [clauses,List.mem_append,or_assoc] at inClause
    rcases inClause with inOrdinary | inCopy | inParity
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inOrdinary
      simp only [emitClause,List.mem_cons,List.not_mem_nil,or_false] at read
      rcases read with rfl | rfl
      · exact left i
      · exact right i
    · obtain ⟨i,_,has⟩ := List.mem_flatMap.mp inCopy
      simp only [copyChecks,List.mem_cons,List.not_mem_nil,or_false] at has
      rcases has with rfl | rfl <;>
        simp only [emitClause,List.mem_cons,List.not_mem_nil,or_false] at read <;>
        rcases read with rfl | rfl <;> first | exact base i | exact copy_lt_bound i
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp inParity
      obtain ⟨j,_,has⟩ := List.mem_flatMap.mp hi
      simp only [pairChecks,List.mem_cons,List.not_mem_nil,or_false] at has
      rcases has with rfl | rfl | rfl | rfl <;>
        simp only [emitClause,List.mem_cons,List.not_mem_nil,or_false] at read <;>
        rcases read with rfl | rfl | rfl <;>
        first | exact base i | exact base j | exact pair_lt_bound i j
  intro e he
  rcases List.mem_append.mp he with head | tail
  · exact small e head
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tail
    exact small r (List.mem_reverse.mp hr)

theorem frontier_at_cut (n cap : Nat) :
    let cut := (stages [] (pre n++post n)).take (pre n).length
    let entries := (reached cap cut).filter fun z => decide (z.1 = good)
    3^n ≤ entries.length * max 1 cap * 2^n := by
  dsimp only
  let cut := (stages [] (pre n++post n)).take (pre n).length
  let entries := (reached cap cut).filter fun z => decide (z.1 = good)
  let bodies := entries.map Prod.snd
  have valid (body : Body) (has : body ∈ bodies) : Valid body := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp has
    exact (reached_agrees cap cut).1 e (List.mem_filter.mp he).1
  have bound (body : Body) (has : body ∈ bodies) : ∀ f ∈ body, f.2.length ≤ max 1 cap := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp has
    exact (reached_layout cap cut e (List.mem_filter.mp he).1).alternatives
  have exactOn (a : Assignment) :
      (∃ b ∈ bodies, Holds b a) ↔ Target n a := by
    rw [← accepted_at_cut n a,← reached_prefix cap (pre n) (post n) good a (by rfl)]
    constructor
    · rintro ⟨body,hb,sat⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      exact ⟨z,(List.mem_filter.mp hz).1,of_decide_eq_true (List.mem_filter.mp hz).2,sat⟩
    · rintro ⟨z,hz,atZ,sat⟩
      exact ⟨z.2,List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,decide_eq_true atZ⟩),sat⟩
  have lower := coupled_lower (n := n) (cap := max 1 cap) bodies valid bound exactOn
  have collapse : max 1 (max 1 cap) = max 1 cap := max_eq_right (le_max_left ..)
  simpa only [bodies,List.length_map,collapse] using lower

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.accepted_at_cut
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.schedule_lengths
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.schedule_labels
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.frontier_at_cut
