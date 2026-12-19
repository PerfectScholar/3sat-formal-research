import ResidualColourPairQuotientNative
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A conserved signed edge sum for cyclic layers with crossed links. -/
namespace CanonicalResidual.ColourApexFold.LayerWinding

open scoped BigOperators

def increment (a b : Fin 3) : Int :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

theorem increment_reverse (a b : Fin 3) : increment a b = -increment b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem increment_unit {a b : Fin 3} (different : a ≠ b) :
    increment a b = 1 ∨ increment a b = -1 := by
  unfold increment
  rw [ite_eq_right different]
  split <;> simp

theorem replace_middle {a b c d : Fin 3} (ab : a ≠ b) (bc : b ≠ c)
    (ad : a ≠ d) (dc : d ≠ c) :
    increment a b + increment b c = increment a d + increment d c := by
  revert ab bc ad dc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

section Band

variable {ι : Type*} [Fintype ι]

def Fits (next : ι ≃ ι) (lo hi : ι → Fin 3) : Prop :=
  ∀ i, lo i ≠ hi (next i) ∧ hi i ≠ lo (next i)

def bandWeight (next : ι ≃ ι) (lo hi : ι → Fin 3) : Int :=
  ∑ i, (increment (lo i) (hi (next i)) + increment (hi i) (lo (next i)))

private theorem reindex (next : ι ≃ ι) (x y : ι → Fin 3) :
    (∑ i, increment (x i) (y (next i))) =
      ∑ i, increment (x (next.symm i)) (y i) := by
  simpa only [Equiv.symm_apply_apply] using
    (next.sum_comp (fun i => increment (x (next.symm i)) (y i)))

theorem band_replace (next : ι ≃ ι) {x y z : ι → Fin 3}
    (below : Fits next x y) (above : Fits next y z) :
    bandWeight next x y = bandWeight next y z := by
  unfold bandWeight
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,reindex next y x,reindex next y z,
    add_comm (∑ i, increment (x i) (y (next i))),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply replace_middle
  · simpa only [Equiv.apply_symm_apply] using (below (next.symm i)).2
  · exact (below i).1
  · simpa only [Equiv.apply_symm_apply] using (above (next.symm i)).1
  · exact (above i).2

theorem band_constant (next : ι ≃ ι) (x : ι → Fin 3) (c : Fin 3) :
    bandWeight next x (fun _ => c) = 0 := by
  unfold bandWeight
  rw [Finset.sum_add_distrib]
  have permute : (∑ i, increment c (x (next i))) = ∑ i, increment c (x i) :=
    next.sum_comp (fun i => increment c (x i))
  rw [permute,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun i _ => by
    change increment (x i) c + increment c (x i) = 0
    rw [increment_reverse c (x i)]
    omega)

private theorem signed_sum {ι : Type*} (s : Finset ι) (f : ι → Int)
    (unit : ∀ i ∈ s,f i = 1 ∨ f i = -1) :
    ∃ t : Int, (∑ i ∈ s,f i) = 2*t + (s.card : Int) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨t,total⟩ := ih (fun i hi => unit i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,Int.natCast_succ,total]
    rcases unit a (Finset.mem_insert_self a s) with positive | negative
    · exact ⟨t,by omega⟩
    · exact ⟨t-1,by omega⟩

theorem odd_bottom_ne_zero (next : ι ≃ ι) (x : ι → Fin 3) (odd : Odd (Fintype.card ι))
    (proper : Fits next x x) : bandWeight next x x ≠ 0 := by
  obtain ⟨t,total⟩ := signed_sum Finset.univ (fun i => increment (x i) (x (next i)))
    (fun i _ => increment_unit (proper i).1)
  obtain ⟨q,parity⟩ := odd
  rw [Finset.card_univ] at total
  unfold bandWeight
  rw [Finset.sum_add_distrib,total]
  omega

theorem layered_incompatible (next : ι ≃ ι) (odd : Odd (Fintype.card ι)) (h : Nat)
    (r : Nat → ι → Fin 3) (c : Fin 3) (base : Fits next (r 0) (r 0))
    (cross : ∀ k < h,Fits next (r k) (r (k+1))) (top : Fits next (r h) (fun _ => c)) : False := by
  have head : ∀ k ≤ h, Fits next (r k) (if k = h then fun _ => c else r (k+1)) := by
    intro k bounded
    split
    · rename_i same
      subst k
      exact top
    · exact cross k (by omega)
  have toRow : ∀ k ≤ h,
      bandWeight next (r 0) (r 0) =
        bandWeight next (r k) (if k = h then fun _ => c else r (k+1)) := by
    intro k
    induction k with
    | zero => intro within; exact band_replace next base (head 0 within)
    | succ k ih =>
      intro within
      have before : k < h := by omega
      have old := ih before.le
      rw [ite_eq_right before.ne] at old
      exact old.trans (band_replace next (cross k before) (head (k+1) within))
  have last := toRow h le_rfl
  rw [ite_eq_left rfl,band_constant] at last
  exact odd_bottom_ne_zero next (r 0) odd base last

end Band

def nextColumn (n i : Nat) : Nat := if i+1 < n then i+1 else 0

def position (n k i : Nat) : Nat := n*k+i

def arcs (n k l : Nat) : List Edge :=
  (List.range n).map fun i => (position n k i,position n l (nextColumn n i))

def crossArcs (n k : Nat) : List Edge := arcs n k (k+1) ++ arcs n (k+1) k

def spokes (n h : Nat) : List Edge :=
  (List.range n).map fun i => (position n h i,position n (h+1) 0)

def required (n h : Nat) : List Edge :=
  arcs n 0 0 ++ ((List.range h).flatMap (crossArcs n) ++ spokes n h)

def vertexAt (g : Graph) (i : Nat) : Nat := g.1[i]?.getD 0

def hasLink (g : Graph) (e : Edge) : Bool := adjacent g (vertexAt g e.1) (vertexAt g e.2)

def shape (g : Graph) (n h : Nat) : Bool :=
  (n % 2 == 1) && decide (position n (h+1) 0 < g.1.length) && (required n h).all (hasLink g)

def atWidth (g : Graph) (n : Nat) : Bool :=
  (List.range g.1.length).any (shape g n)

def rejects (g : Graph) : Bool := (List.range g.1.length).any (atWidth g)

theorem next_column_eq {n : Nat} (i : Fin n) : ((finRotate n i : Fin n) : Nat) = nextColumn n i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases before : (i : Nat) + 1 < n+1
    · have ne : i ≠ Fin.last n := by
        intro same
        rw [same,Fin.val_last] at before
        omega
      rw [coe_finRotate_of_ne_last ne, nextColumn,ite_eq_left before]
    · have same : i = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [coe_finRotate,ite_eq_left same,nextColumn,ite_eq_right before]

theorem shape_sound {g : Graph} {n h : Nat} (hit : shape g n h = true) : ¬ Colourable g 3 := by
  rintro ⟨paint,fit⟩
  have ⟨⟨parity,room⟩,edges⟩ := Bool.and_eq_true_iff.mp hit |>.imp Bool.and_eq_true_iff.mp id
  have endpoint : position n (h+1) 0 < g.1.length := of_decide_eq_true room
  have odd : Odd n := by
    have bit : n % 2 = 1 := beq_iff_eq.mp parity
    exact ⟨n / 2,by omega⟩
  let x (k : Nat) (i : Fin n) := paint (vertexAt g (position n k i))
  let c := paint (vertexAt g (position n (h+1) 0))
  have vertexB {k : Nat} (hk : k ≤ h) (i : Fin n) : position n k i < g.1.length := by
    have bounded := Nat.mul_le_mul_left n hk
    simp only [position,Nat.mul_succ,Nat.add_zero] at endpoint ⊢
    omega
  have live {j : Nat} (hj : j < g.1.length) : vertexAt g j ∈ g.1 := by
    simp only [vertexAt,List.getElem?_eq_getElem hj,Option.getD_some]
    exact List.getElem_mem _
  have forbids {u v : Nat} (hu : u < g.1.length) (hv : v < g.1.length)
      (edge : (u,v) ∈ required n h) : paint (vertexAt g u) ≠ paint (vertexAt g v) :=
    fit _ (live hu) _ (live hv) (List.all_eq_true.mp edges _ edge)
  have arc k l (hk : k ≤ h) (hl : l ≤ h) (sub : arcs n k l ⊆ required n h) (i : Fin n) :
      x k i ≠ x l (finRotate n i) := by
    apply forbids (vertexB hk i) (vertexB hl (finRotate n i))
    apply sub
    rw [next_column_eq i]
    exact List.mem_map_of_mem (List.mem_range.mpr i.isLt)
  have base : Fits (finRotate n) (x 0) (x 0) := fun i =>
    let no := arc 0 0 (Nat.zero_le _) (Nat.zero_le _) (fun _ e => List.mem_append_left _ e) i
    ⟨no,no⟩
  have cross : ∀ k < h,Fits (finRotate n) (x k) (x (k+1)) := by
    intro k hk i
    have sub : crossArcs n k ⊆ required n h := fun _ inside =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,inside⟩))
    exact ⟨arc k (k+1) hk.le hk (fun _ e => sub (List.mem_append_left _ e)) i,
      arc (k+1) k hk hk.le (fun _ e => sub (List.mem_append_right _ e)) i⟩
  have spike (i : Fin n) : x h i ≠ c := by
    apply forbids (vertexB le_rfl i) endpoint
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_range.mpr i.isLt)
  exact layered_incompatible (finRotate n) (by simpa using odd) h x c base cross
    (fun i => ⟨spike i,(spike (finRotate n i)).symm⟩)

theorem rejects_sound {g : Graph} (hit : rejects g = true) : ¬ Colourable g 3 := by
  obtain ⟨n,_,wide⟩ := List.any_eq_true.mp hit
  obtain ⟨h,_,tall⟩ := List.any_eq_true.mp wide
  exact shape_sound tall

open Cslib.Logic.PL PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

def attempt (s : Mixed) : Option Bool :=
  match readGraph s with
  | some g => if rejects g then some false else none
  | none => none

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  unfold attempt at hit
  cases found : readGraph s with
  | none => simp [found] at hit
  | some g =>
    cases bad : rejects g
    · simp [found,bad] at hit
    · have no : b = false := by simpa [found,bad] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun sat => rejects_sound bad ((read_graph_exact found).mp sat))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => PairQuotient.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact PairQuotient.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : PairQuotient.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (PairQuotient.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.ColourApexFold.LayerWinding
