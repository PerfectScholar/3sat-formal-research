import ResidualAffineObservationRankSharedShape

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineClauseVolume (Query)
open AffineRows (encEqn encSystem)
open ClosedComponentSqueeze (assignments assignments_count)

set_option maxHeartbeats 2500000
set_option maxRecDepth 14500

theorem Within.weaken {f g : CNF Nat} {p : Query} (within : Within f p)
    (names : f.vars ⊆ g.vars) (size : (encCNF f).length ≤ (encCNF g).length) :
    Within g p := by
  have count : f.distinctVars.length ≤ g.distinctVars.length :=
    (CNF.nodup_distinctVars f).length_le_of_subset
      (fun _ h => CNF.mem_distinctVars.mpr (names (CNF.mem_distinctVars.mp h)))
  exact ⟨(fun _ h => names (within.cnfNames h)),within.cnfBits.trans size,(fun _ h => names (within.affineNames h)),
    within.affineCount.trans (Nat.add_le_add_right count 1),fun e he =>
    (within.affineRowBits e he).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 size) 1)⟩

theorem key_within {f : CNF Nat} {ps : List Query} {q : Query} (used : q ∈ ps) (h : Within f q) :
    Within f (key (pool ps) q) := by
  let p := key (pool ps) q
  have rows : p.1 ⊆ q.1 := fun e he => (key_board used e).mp he
  have clauses : p.2 ⊆ q.2 := fun c hc => (key_clause used c).mp hc
  have rowsUnique : p.1.Nodup := (List.nodup_dedup _).filter _
  have clausesUnique : p.2.Nodup := (List.nodup_dedup _).filter _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp hv
    exact h.cnfNames (CNF.mem_vars.mpr ⟨r,clauses hr,s,lit⟩)
  · exact (nodup_encoding_le (encList (encPair encNat encBool)) clausesUnique clauses).trans h.cnfBits
  · intro v hv
    obtain ⟨e,he,on⟩ := XORSAT.mem_labels.mp hv
    exact h.affineNames (XORSAT.mem_labels.mpr ⟨e,rows he,on⟩)
  · exact (rowsUnique.length_le_of_subset rows).trans h.affineCount
  · exact fun e he => h.affineRowBits e (rows he)

theorem child_within {k : Nat} {q p : Query} {cut : List Nat} (used : p ∈ keys (menus k q cut)) :
    Within q.2 p := by
  let raw := rawMenus k q cut
  have seen : p ∈ (raw.map (List.map (key (pool raw.flatten)))).flatten := List.mem_dedup.mp used
  obtain ⟨ms,listed,inMs⟩ := List.mem_flatten.mp seen
  obtain ⟨rs,rawListed,rfl⟩ := List.mem_map.mp listed
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inMs
  have earlier : r ∈ raw.flatten := List.mem_flatten.mpr ⟨rs,rawListed,hr⟩
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp rawListed
  exact key_within earlier (pieces_within (q := condition q (cutBasis q.1 cut) w) hr)

theorem chosen_child_within {k : Nat} {q p : Query} {plan : Plan}
    (hit : choose k q = some plan) (used : p ∈ keys plan.2) : Within q.2 p := by
  rw [(choose_sound hit).1] at used
  exact child_within used

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (small : ∀ x ∈ xs, f x ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have added := Nat.add_le_add (ih fun y hy => small y (List.mem_cons_of_mem _ hy))
      (small x List.mem_cons_self)
    rw [Nat.add_comm (f x)]
    exact added

theorem child_count_le {k : Nat} {q : Query} {cut : List Nat} (fit : rank q.1 cut ≤ k) :
    (keys (menus k q cut)).length ≤ 2^k * (q.2.distinctVars.length + 1) := by
  let words := assignments k (cutBasis q.1 cut)
  let raw := rawMenus k q cut
  have rawCount : raw.flatten.length ≤ words.length * (q.2.distinctVars.length + 1) := by
    change (words.map (phasePackets q cut)).flatten.length ≤ _
    rw [List.length_flatten,List.map_map]
    exact sum_bound words (fun w => (phasePackets q cut w).length) _ (fun w _ =>
      piece_count (condition q (cutBasis q.1 cut) w))
  have normalizedCount : (menus k q cut).flatten.length = raw.flatten.length := by
    simp only [menus,List.length_flatten,List.map_map,Function.comp_def,List.length_map,raw]
  have dedup := (List.dedup_sublist (menus k q cut).flatten).length_le
  have phases : words.length ≤ 2^k := by
    rw [assignments_count fit]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) fit
  exact dedup.trans ((normalizedCount ▸ rawCount).trans (Nat.mul_le_mul_right _ phases))

theorem chosen_child_count {k : Nat} {q : Query} {plan : Plan} (hit : choose k q = some plan) :
    (keys plan.2).length ≤ 2^k * (q.2.distinctVars.length + 1) := by
  obtain ⟨form,_,_,fit,_⟩ := choose_sound hit
  rw [form]
  exact child_count_le fit

inductive Reachable (k : Nat) (root : Query) : Query → Prop where
  | initial : Reachable k root root
  | child {q p : Query} {plan : Plan} : Reachable k root q → choose k q = some plan →
    p ∈ keys plan.2 → Reachable k root p

theorem reachable_within_or_root {k : Nat} {root p : Query} (path : Reachable k root p) :
    p = root ∨ Within root.2 p := by
  induction path with
  | initial => exact Or.inl rfl
  | child reached hit used ih =>
    have step := chosen_child_within hit used
    rcases ih with rfl | parent
    · exact Or.inr step
    · exact Or.inr (step.weaken parent.cnfNames parent.cnfBits)

theorem rank_le_vars (q : Query) : observationRank q ≤ q.2.distinctVars.length :=
  cutBasis_bound q.1 q.2.distinctVars

theorem reachable_cnf_scope {k : Nat} {root p : Query} (path : Reachable k root p) :
    p.2.distinctVars ⊆ root.2.distinctVars := by
  rcases reachable_within_or_root path with rfl | within
  · exact List.Subset.refl _
  · exact fun _ h => CNF.mem_distinctVars.mpr (within.cnfNames (CNF.mem_distinctVars.mp h))

theorem reachable_rank_le {k : Nat} {root p : Query} (path : Reachable k root p) :
    observationRank p ≤ root.2.distinctVars.length :=
  (rank_le_vars p).trans ((CNF.nodup_distinctVars p.2).length_le_of_subset (reachable_cnf_scope path))

def bitBudget (bits : Nat) : Nat := 2 * ((bits+1) * (12*bits+9)) + 1 + bits

theorem within_bit_bound {f : CNF Nat} {p : Query} (within : Within f p) :
    (encQuery p).length ≤ bitBudget (encCNF f).length := by
  let bits := (encCNF f).length
  have names : f.distinctVars.length ≤ bits := by
    simpa only [CNF.length_distinctVars] using f.numVars_le_length_vars.trans (SAT.length_vars_le f)
  have row (e : AffineRows.Eqn) (he : e ∈ p.1) : (encEqn e).length ≤ 6*bits+4 := by
    have raw := within.affineRowBits e he
    change (encList encNat e.vars).length ≤ 3*bits+1 at raw
    rw [encEqn,encAffineEquation_apply,length_encPair]
    cases e.rhs <;> simp only [encBool_apply,List.length_singleton] <;> omega
  have system : (encSystem p.1).length ≤ (bits+1)*(12*bits+9) := by
    have final := length_encList_le encEqn p.1 row
    refine final.trans ?_
    have count := within.affineCount.trans (Nat.add_le_add_right names 1)
    change p.1.length * (2 * (6*bits+4) + 1) ≤ (bits+1)*(12*bits+9)
    rw [show 2 * (6*bits+4) + 1 = 12*bits+9 by omega]
    exact Nat.mul_le_mul_right _ count
  rw [encQuery,length_encPair,bitBudget]
  have formula := within.cnfBits
  dsimp only [bits] at system
  omega

theorem reachable_bit_bound {k : Nat} {root p : Query} (path : Reachable k root p) :
    (encQuery p).length ≤ bitBudget (encQuery root).length := by
  have budget (a b : Nat) (le : a ≤ b) : bitBudget a ≤ bitBudget b := by
    unfold bitBudget
    apply Nat.add_le_add
    · apply Nat.add_le_add_right
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right le 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 12 le) 9))
    · exact le
  rcases reachable_within_or_root path with rfl | within
  · unfold bitBudget
    omega
  · exact (within_bit_bound within).trans (budget _ _ (length_le_encPair_right encSystem encCNF root))

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared