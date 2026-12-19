import ResidualColourPaletteBoundaryGateWitnessDominanceClosure
import ResidualColourPaletteBoundaryGateWitnessExchangeFamily

/-! A chain with a fixed singleton at its right boundary. Each full
projection removes the right-hand option of just one more chain row. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure.Chain

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

def a (i : Nat) : Lit := (2*i+2,true)
def b (i : Nat) : Lit := (2*i+3,true)
def guard : Lit := (0,true)

def edges (n : Nat) : List (Nat × Nat) :=
  ((List.range n).map fun i => ((b i).1,(a (i+1)).1)) ++ [((b n).1,guard.1)]

def board (n : Nat) : CNF Nat := (edges n).map Exchange.Family.forbid

def menu (k i : Nat) : Clause Nat := if i < k then [a i] else [a i,b i]

def rows (n k : Nat) : CNF Nat := [guard] :: (List.range (n+1)).map (menu k)

def oracle (n : Nat) := build (board n)
def censusAt (n k : Nat) := Exchange.Quotient.census (oracle n,rows n k)

private theorem member_edge {n x y : Nat} :
    (x,y) ∈ edges n ↔
      (∃ i < n,x = (b i).1 ∧ y = (a (i+1)).1) ∨ (x = (b n).1 ∧ y = guard.1) := by
  simp only [edges,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro (⟨i,hi,hx,hy⟩ | ⟨hx,hy⟩)
    · exact .inl ⟨i,hi,hx.symm,hy.symm⟩
    · exact .inr ⟨hx,hy⟩
  · rintro (⟨i,hi,hx,hy⟩ | ⟨hx,hy⟩)
    · exact .inl ⟨i,hi,hx.symm,hy.symm⟩
    · exact .inr ⟨hx,hy⟩

private theorem noLoop {n x y : Nat} (edge : (x,y) ∈ edges n) : x ≠ y := by
  rcases member_edge.mp edge with ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp [a,b,guard] <;> omega

private theorem board_binary (n : Nat) : Binary (board n) := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

private theorem conflict_iff {n x y : Nat} :
    conflict (oracle n,(x,true),(y,true)) = true ↔ (x,y) ∈ edges n ∨ (y,x) ∈ edges n := by
  constructor
  · intro hit
    by_contra none
    let assign : Nat → Bool := fun v => (v == x) || (v == y)
    have valid : (board n).eval assign = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨⟨p,q⟩,edge,rfl⟩ := List.mem_map.mp hr
      by_cases both : assign p = true
      · have noQ : assign q = false := by
          apply Bool.eq_false_iff.mpr
          intro qOn
          have chooseP : p = x ∨ p = y := by simpa [assign] using both
          have chooseQ : q = x ∨ q = y := by simpa [assign] using qOn
          have apart := noLoop edge
          rcases chooseP with rfl | rfl <;> rcases chooseQ with rfl | rfl
          · exact apart rfl
          · exact none (.inl edge)
          · exact none (.inr edge)
          · exact apart rfl
        simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,both,noQ]
      · simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,Bool.eq_false_iff.mpr both]
    have live : BinaryClauseMinimum.Model (board n) [(x,true),(y,true)] := ⟨assign,valid,by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> simp [assign]⟩
    exact Bool.false_ne_true (((pair_compatible (board_binary n) _ _).mpr live).symm.trans hit)
  · intro edge
    by_contra none
    obtain ⟨assign,valid,fits⟩ :=
      (pair_compatible (board_binary n) (x,true) (y,true)).mp (Bool.eq_false_iff.mpr none)
    have hx : assign x = true := fits _ List.mem_cons_self
    have hy : assign y = true := fits _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases edge with xy | yx
    · have yes := (CNF.eval_eq_true_iff ..).mp valid _ (List.mem_map_of_mem (f := Exchange.Family.forbid) xy)
      simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,hx,hy] at yes
    · have yes := (CNF.eval_eq_true_iff ..).mp valid _ (List.mem_map_of_mem (f := Exchange.Family.forbid) yx)
      simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,hx,hy] at yes

private theorem a_conflict {n i t : Nat} :
    conflict (oracle n,a i,(t,true)) = true ↔ ∃ j < n,j+1=i ∧ t=(b j).1 := by
  rw [show a i = ((a i).1,true) from rfl,conflict_iff,member_edge,member_edge]
  constructor
  · rintro ((⟨j,hj,left,right⟩ | ⟨left,right⟩) | (⟨j,hj,left,right⟩ | ⟨left,right⟩))
    · dsimp [a,b] at left
      omega
    · dsimp [a,b] at left
      omega
    · have eq : j+1=i := by dsimp [a,b] at right; omega
      exact ⟨j,hj,eq,left⟩
    · dsimp [a,guard] at right
      omega
  · rintro ⟨j,hj,rfl,rfl⟩
    exact .inr (.inl ⟨j,hj,rfl,rfl⟩)

private theorem b_conflict {n i t : Nat} :
    conflict (oracle n,b i,(t,true)) = true ↔
      (i < n ∧ t=(a (i+1)).1) ∨ (i=n ∧ t=guard.1) := by
  rw [show b i = ((b i).1,true) from rfl,conflict_iff,member_edge,member_edge]
  constructor
  · rintro ((⟨j,hj,left,right⟩ | ⟨left,right⟩) | (⟨j,hj,left,right⟩ | ⟨left,right⟩))
    · have eq : i=j := by dsimp [b] at left; omega
      subst j
      exact .inl ⟨hj,right⟩
    · have eq : i=n := by dsimp [b] at left; omega
      exact .inr ⟨eq,right⟩
    · dsimp [a,b] at right
      omega
    · dsimp [b,guard] at right
      omega
  · rintro (⟨hi,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl (.inl ⟨i,hi,rfl,rfl⟩)
    · exact .inl (.inr ⟨rfl,rfl⟩)

private theorem row_seen {n k i : Nat} (hi : i ≤ n) : menu k i ∈ rows n k :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))

private theorem in_alpha {n k : Nat} {l : Lit} :
    l ∈ (censusAt n k).2.2 ↔ ∃ r ∈ rows n k,l ∈ r := by
  change l ∈ (rows n k).flatten.dedup ↔ _
  simp only [List.mem_dedup,List.mem_flatten]

private theorem first_alpha {n k i : Nat} (hi : i ≤ n) : a i ∈ (censusAt n k).2.2 := by
  refine in_alpha.mpr ⟨_,row_seen hi,?_⟩
  by_cases inside : i < k <;> simp [menu,inside]

private theorem guard_alpha (n k : Nat) : guard ∈ (censusAt n k).2.2 :=
  in_alpha.mpr ⟨[guard],List.mem_cons_self,List.mem_cons_self⟩

private theorem second_alpha {n k i : Nat} :
    b i ∈ (censusAt n k).2.2 ↔ i ≤ n ∧ k ≤ i := by
  constructor
  · intro used
    obtain ⟨r,hr,find⟩ := in_alpha.mp used
    rcases List.mem_cons.mp hr with rfl | tail
    · have p := congrArg Prod.fst (List.mem_singleton.mp find)
      dsimp [b,guard] at p
      omega
    · obtain ⟨j,range,rfl⟩ := List.mem_map.mp tail
      have size := List.mem_range.mp range
      by_cases before : j < k
      · have p : (b i).1 = (a j).1 := by
          have eq : b i = a j := by simpa [menu,before] using find
          exact congrArg Prod.fst eq
        dsimp [a,b] at p
        omega
      · have options : b i = a j ∨ b i = b j := by simpa [menu,before] using find
        rcases options with p | p
        · have v := congrArg Prod.fst p
          dsimp [a,b] at v
          omega
        · have v := congrArg Prod.fst p
          dsimp [b] at v
          omega
  · rintro ⟨hi,hk⟩
    exact in_alpha.mpr ⟨_,row_seen hi,by simp [menu,Nat.not_lt_of_le hk]⟩

private theorem alpha_positive {n k : Nat} {l : Lit} (seen : l ∈ (censusAt n k).2.2) :
    l.2 = true := by
  obtain ⟨r,hr,found⟩ := in_alpha.mp seen
  rcases List.mem_cons.mp hr with rfl | old
  · obtain rfl := List.mem_singleton.mp found
    rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
    by_cases before : i < k
    · have eq : l = a i := by simpa [menu,before] using found
      exact eq ▸ rfl
    · have eq : l = a i ∨ l = b i := by simpa [menu,before] using found
      rcases eq with rfl | rfl <;> rfl

private theorem kept_by_row {n k : Nat} {r : Clause Nat} {l : Lit}
    (row : r ∈ rows n k) (used : l ∈ r)
    (only : ∀ x ∈ r,Replaces (censusAt n k) x l → x = l) :
    l ∈ kept (censusAt n k) := by
  obtain ⟨x,xKept,sub⟩ := kept_replaces (in_alpha.mpr ⟨r,row,used⟩)
  have same := only x (sub.1 r row used) sub
  exact same ▸ xKept

private theorem guard_kept (n k : Nat) : guard ∈ kept (censusAt n k) :=
  kept_by_row List.mem_cons_self List.mem_cons_self fun _ hr _ => List.mem_singleton.mp hr

private theorem next_conflicts {n k i : Nat} (hi : i ≤ n) :
    ∃ t ∈ (censusAt n k).2.2,conflict (oracle n,b i,t) = true ∧ conflict (oracle n,a i,t) = false := by
  by_cases h : i < n
  · refine ⟨a (i+1),first_alpha (by omega),b_conflict.mpr (.inl ⟨h,rfl⟩),?_⟩
    apply Bool.eq_false_iff.mpr
    intro no
    obtain ⟨j,_,_,eq⟩ := a_conflict.mp no
    dsimp [a,b] at eq
    omega
  · have eq : i=n := by omega
    refine ⟨guard,guard_alpha _ _,b_conflict.mpr (.inr ⟨eq,rfl⟩),?_⟩
    apply Bool.eq_false_iff.mpr
    intro no
    obtain ⟨j,_,_,same⟩ := a_conflict.mp no
    dsimp [guard,b] at same
    omega

private theorem first_kept {n k i : Nat} (hi : i ≤ n) : a i ∈ kept (censusAt n k) := by
  apply kept_by_row (row_seen hi) (r := menu k i) (by by_cases h : i<k <;> simp [menu,h])
  intro x hx safe
  by_cases early : i < k
  · simpa [menu,early] using hx
  · have candidates : x = a i ∨ x = b i := by simpa [menu,early] using hx
    rcases candidates with rfl | rfl
    · rfl
    · obtain ⟨t,alpha,hit,open_⟩ := next_conflicts (k := k) hi
      exact (Bool.false_ne_true ((safe.2 t alpha open_).symm.trans hit)).elim

private theorem second_kept {n k i : Nat} (hi : i ≤ n) (later : k < i) :
    b i ∈ kept (censusAt n k) := by
  have notEarly : ¬ i < k := by omega
  apply kept_by_row (row_seen hi) (r := menu k i) (by simp [menu,notEarly])
  intro x hx safe
  have candidates : x = a i ∨ x = b i := by simpa [menu,notEarly] using hx
  rcases candidates with rfl | rfl
  · have before := (second_alpha (n := n) (k := k) (i := i-1)).mpr ⟨by omega,by omega⟩
    have hit : conflict (oracle n,a i,b (i-1)) = true :=
      a_conflict.mpr ⟨i-1,by omega,by omega,rfl⟩
    have clear : conflict (oracle n,b i,b (i-1)) = false := by
      apply Bool.eq_false_iff.mpr
      intro impossible
      rcases b_conflict.mp impossible with ⟨_,eq⟩ | ⟨_,eq⟩ <;> dsimp [a,b,guard] at eq <;> omega
    exact (Bool.false_ne_true ((safe.2 _ before clear).symm.trans hit)).elim
  · rfl

private theorem frontier_removed {n k : Nat} (hk : k ≤ n) :
    b k ∉ kept (censusAt n k) := by
  apply strict_removes (first_alpha hk)
  · constructor
    · intro r hr has
      rcases List.mem_cons.mp hr with rfl | old
      · have e := congrArg Prod.fst (List.mem_singleton.mp has)
        dsimp [b,guard] at e
        omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
        by_cases early : i<k
        · have p : b k = a i := by simpa [menu,early] using has
          have eq := congrArg Prod.fst p
          dsimp [a,b] at eq
          omega
        · have p : b k = a i ∨ b k = b i := by simpa [menu,early] using has
          rcases p with p | p
          · have eq := congrArg Prod.fst p
            dsimp [a,b] at eq
            omega
          · have eq := congrArg Prod.fst p
            dsimp [b] at eq
            have same : i=k := by omega
            subst i
            simp [menu]
    · intro t alpha _known
      apply Bool.eq_false_iff.mpr
      intro clash
      have positive := alpha_positive alpha
      obtain ⟨name,flag⟩ := t
      change flag = true at positive
      subst flag
      obtain ⟨j,_,eq,rfl⟩ := a_conflict.mp clash
      have bounds := second_alpha.mp alpha
      omega
  · intro backs
    obtain ⟨t,alpha,hit,open_⟩ := next_conflicts (k := k) hk
    exact Bool.false_ne_true ((backs.2 t alpha open_).symm.trans hit)

theorem step_stage (n k : Nat) (hk : k ≤ n) : step (oracle n) (rows n k) = rows n (k+1) := by
  let keptNow := kept (censusAt n k)
  change (([guard] :: (List.range (n+1)).map (menu k)).map (fun r => narrowRow (keptNow,r))) = _
  have guardOk : guard ∈ keptNow := guard_kept n k
  have guardSame : narrowRow (keptNow,[guard]) = [guard] := by simp [narrowRow,guardOk]
  change _ = [guard] :: (List.range (n+1)).map (menu (k+1))
  simp only [List.map_cons,List.map_map,guardSame,List.cons.injEq,true_and]
  apply List.map_inj_left.mpr
  intro i seen
  have hi : i ≤ n := by have := List.mem_range.mp seen; omega
  have goodA : a i ∈ keptNow := first_kept (k := k) hi
  rcases lt_trichotomy i k with early | current | later
  · have early' : i < k+1 := by omega
    simp [menu,early,early',narrowRow,goodA]
  · subst i
    have badB : b k ∉ keptNow := frontier_removed hk
    simp [menu,narrowRow,goodA,badB]
  · have goodB : b i ∈ keptNow := second_kept hi later
    have early : ¬ i < k := by omega
    have early' : ¬ i < k+1 := by omega
    have apart : a i ≠ b i := by
      intro same
      have eq := congrArg Prod.fst same
      dsimp [a,b] at eq
      omega
    simp [menu,early,early',narrowRow,goodA,goodB,List.dedup_cons_of_notMem,apart]

theorem chain_rounds (n k : Nat) (hk : k ≤ n+1) :
    (step (oracle n))^[k] (rows n 0) = rows n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact step_stage n k (by omega)

theorem chain_still_moves (n k : Nat) (hk : k < n+1) :
    step (oracle n) ((step (oracle n))^[k] (rows n 0)) ≠ (step (oracle n))^[k] (rows n 0) := by
  rw [chain_rounds n k (by omega),step_stage n k (by omega)]
  intro same
  have before : b k ∈ (censusAt n k).2.2 := second_alpha.mpr ⟨by omega,le_rfl⟩
  have after : b k ∈ (censusAt n (k+1)).2.2 := by
    change b k ∈ (rows n (k+1)).flatten.dedup
    rw [same]
    exact before
  have impossible := (second_alpha.mp after).2
  omega

theorem chain_fixed_at_end (n : Nat) :
    step (oracle n) ((step (oracle n))^[n+1] (rows n 0)) = (step (oracle n))^[n+1] (rows n 0) := by
  rw [chain_rounds n (n+1) le_rfl]
  let keptNow := kept (censusAt n (n+1))
  change (([guard] :: (List.range (n+1)).map (menu (n+1))).map (fun r => narrowRow (keptNow,r))) = _
  have guardOk : guard ∈ keptNow := guard_kept n (n+1)
  have guardSame : narrowRow (keptNow,[guard]) = [guard] := by simp [narrowRow,guardOk]
  change _ = [guard] :: (List.range (n+1)).map (menu (n+1))
  simp only [List.map_cons,List.map_map,guardSame,List.cons.injEq,true_and]
  apply List.map_inj_left.mpr
  intro i found
  have hi := List.mem_range.mp found
  have good : a i ∈ keptNow := first_kept (by omega)
  simp [menu,hi,narrowRow,good]

theorem chain_binary_stops_before_contraction (n : Nat) :
    reduce (oracle n,rows n 0) = rows n 0 := by
  have short : Short (rows n 0) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | later
    · decide
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp later
      simp [menu]
  have ready := shortTest_exact.mpr short
  have stopped : tick (oracle n,true) (initial true (rows n 0)) = initial true (rows n 0) := by
    simp [tick,initial,ready]
  unfold reduce execute
  rw [Function.iterate_fixed stopped]
  rfl

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure.Chain
