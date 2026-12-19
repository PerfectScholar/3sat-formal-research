import ResidualScopeGuardCollectiveCut
import ResidualGuardCycle

/-! A common pivot can summarize a contradiction whose support needs every chain. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Collective.Cycle

open Cslib.Logic.PL
open GuardAnchorChain (Lit)

def edgeRows (n i : Nat) : CNF Nat :=
  if i+1 < n then
    [[(i+1,false),(0,false),(i+2,true)],[(i+1,true),(0,false),(i+2,false)]]
  else
    [[(i+1,true),(0,false),(1,true)],[(i+1,false),(0,false),(1,false)]]

def support (n : Nat) : CNF Nat := (List.range n).flatMap (edgeRows n)

def target (n : Nat) : Clause Nat := [(n+1,true),(0,true),(n+2,true)]

def source (n : Nat) : CNF Nat := target n :: support n

private theorem edge_origin {n i : Nat} {r : Clause Nat} (used : r ∈ edgeRows n i) :
    (GuardManyChains.head r).1 = i+1 ∧ (GuardManyChains.middle r).1 = 0 := by
  by_cases path : i+1 < n <;> simp [edgeRows,path] at used <;>
    rcases used with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem support_length (n : Nat) : (support n).length = 2*n := by
  have two : ∀ i, (edgeRows n i).length = 2 := by
    intro i
    by_cases path : i+1 < n <;> simp [edgeRows,path]
  simp [support,List.length_flatMap,two,Nat.mul_comm]

theorem support_nodup (n : Nat) : (support n).Nodup := by
  rw [support,List.nodup_flatMap]
  refine ⟨?_,List.nodup_range.imp ?_⟩
  · intro i _
    by_cases path : i+1 < n <;> simp [edgeRows,path]
  · intro i j apart
    apply List.disjoint_left.mpr
    intro r hi hj
    have si := (edge_origin hi).1
    have sj := (edge_origin hj).1
    exact apart (by omega)

theorem source_shape {n : Nat} (length : 3 ≤ n) : (source n).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_cons.mp used with rfl | exterior
  · simp [target,Clause.IsExactThreeDistinct]
  · obtain ⟨i,inside,hit⟩ := List.mem_flatMap.mp exterior
    have below := List.mem_range.mp inside
    by_cases path : i+1 < n <;> simp [edgeRows,path] at hit <;>
      rcases hit with rfl | rfl <;> simp [Clause.IsExactThreeDistinct] <;> omega

theorem source_common (n : Nat) : CommonMiddle (source n) 0 := by
  intro r used
  rcases List.mem_cons.mp used with rfl | exterior
  · rfl
  · obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp exterior
    exact (edge_origin hit).2

private theorem edge_eval (n i : Nat) (a : Nat → Bool) :
    (edgeRows n i).eval a = (GuardCycle.guardedRows n i).eval a := by
  by_cases path : i+1 < n <;>
    simp [edgeRows,GuardCycle.guardedRows,GuardCycle.edge,path,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Bool.or_left_comm]

theorem support_exact {n : Nat} (length : 3 ≤ n) (a : Nat → Bool) :
    (support n).eval a = true ↔ a 0 = false := by
  rw [← GuardCycle.full_summary length a]
  simp only [support,GuardCycle.cycle,CNF.eval_flatMap_eq_true_iff,edge_eval]

private def cut (n p : Nat) (flip : Bool) (v : Nat) : Bool :=
  if v = 0 then true
  else if n < v then false
  else decide (p+1 < n ∧ v ≤ p+1) != flip

private theorem cut_inside {n p v : Nat} (pos : v ≠ 0) (bounded : v ≤ n) (flip : Bool) :
    cut n p flip v = (decide (p+1 < n ∧ v ≤ p+1) != flip) := by
  simp [cut,pos,not_lt_of_ge bounded]

private theorem edge_true_elsewhere {n p i : Nat} (hp : p < n) (hi : i < n) (off : i ≠ p) (flip : Bool) :
    (edgeRows n i).eval (cut n p flip) = true := by
  rw [edge_eval]
  have zero : cut n p flip 0 = true := by simp [cut]
  have active : (GuardCycle.guardedRows n i).eval (cut n p flip) = true ↔
      (GuardCycle.edge n i).eval (cut n p flip) = true := by
    simp [CNF.eval_eq_true_iff,GuardCycle.guardedRows,Clause.eval_cons,zero]
  rw [active,GuardCycle.edge_eval]
  by_cases path : i+1 < n
  · have same : (p+1 < n ∧ i+1 ≤ p+1) ↔ (p+1 < n ∧ i+2 ≤ p+1) := by omega
    simp only [path,ite_true,cut_inside (show i+1 ≠ 0 by omega) (show i+1 ≤ n by omega),
      cut_inside (show i+2 ≠ 0 by omega) (show i+2 ≤ n by omega),same]
  · have earlier : p+1 < n := by omega
    have start : 1 ≤ p+1 := by omega
    have finish : ¬ i+1 ≤ p+1 := by omega
    simp only [path,ite_false,cut_inside (show i+1 ≠ 0 by omega) (show i+1 ≤ n by omega),
      cut_inside (show (1 : Nat) ≠ 0 by decide) (show 1 ≤ n by omega),earlier,start,finish]
    cases flip <;> decide

private theorem omitted_row {n p : Nat} (hp : p < n) {r : Clause Nat} (used : r ∈ edgeRows n p) :
    ∃ flip : Bool, ∀ c ∈ edgeRows n p, c ≠ r → c.eval (cut n p flip) = true := by
  have zero (flip : Bool) : cut n p flip 0 = true := by simp [cut]
  by_cases path : p+1 < n
  · have left (flip : Bool) : cut n p flip (p+1) = !flip := by
      rw [cut_inside (by omega) (by omega)]
      simp [path]
    have right (flip : Bool) : cut n p flip (p+2) = flip := by
      rw [cut_inside (by omega) (by omega)]
      simp [show ¬ p+2 ≤ p+1 by omega]
    simp only [edgeRows,path,ite_true,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · refine ⟨false,?_⟩
      intro c hc different
      simp only [edgeRows,path,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · exact (different rfl).elim
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,zero,left,right]
    · refine ⟨true,?_⟩
      intro c hc different
      simp only [edgeRows,path,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,zero,left,right]
      · exact (different rfl).elim
  · have side (flip : Bool) {v : Nat} (positive : v ≠ 0) (inside : v ≤ n) :
        cut n p flip v = flip := by
      rw [cut_inside positive inside]
      simp [path]
    have left (flip : Bool) := side flip (show p+1 ≠ 0 by omega) (show p+1 ≤ n by omega)
    have right (flip : Bool) := side flip (show (1 : Nat) ≠ 0 by decide) (show 1 ≤ n by omega)
    simp only [edgeRows,path,ite_false,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · refine ⟨false,?_⟩
      intro c hc different
      simp only [edgeRows,path,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · exact (different rfl).elim
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,zero,left,right]
    · refine ⟨true,?_⟩
      intro c hc different
      simp only [edgeRows,path,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,zero,left,right]
      · exact (different rfl).elim

theorem proper_support {n : Nat} {todo : CNF Nat} (sub : todo ⊆ support n)
    (few : todo.length < 2*n) :
    ∃ a, todo.eval a = true ∧ a 0 = true ∧ a (n+1) = false ∧ a (n+2) = false := by
  classical
  have notAll : ¬ (support n).toFinset ⊆ todo.toFinset := by
    intro all
    have atMost : (support n).length ≤ todo.length := by
      rw [← List.toFinset_card_of_nodup (support_nodup n)]
      exact (Finset.card_le_card all).trans (List.toFinset_card_le todo)
    rw [support_length] at atMost
    omega
  obtain ⟨r,hr,miss⟩ := Finset.not_subset.mp notAll
  obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hr)
  have hp' := List.mem_range.mp hp
  obtain ⟨flip,repair⟩ := omitted_row hp' used
  refine ⟨cut n p flip,(CNF.eval_eq_true_iff ..).mpr ?_,by simp [cut],by simp [cut],by simp [cut]⟩
  intro c hc
  obtain ⟨i,hi,belongs⟩ := List.mem_flatMap.mp (sub hc)
  by_cases same : i = p
  · subst i
    exact repair c belongs (fun eq => miss (List.mem_toFinset.mpr (eq ▸ hc)))
  · exact (CNF.eval_eq_true_iff ..).mp (edge_true_elsewhere hp' (List.mem_range.mp hi) same flip) c belongs

def chosen (n : Nat) (keep : Nat → Bool) : CNF Nat :=
  (((support n).zipIdx 1).filter fun p => keep p.2).map Prod.fst

private theorem chosen_sub (n : Nat) (keep : Nat → Bool) : chosen n keep ⊆ support n := by
  intro r used
  obtain ⟨⟨c,i⟩,seen,rfl⟩ := List.mem_map.mp used
  exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp seen).1

private theorem selected_seed (n : Nat) {keep : Nat → Bool} (seed : keep 0 = true) :
    selected (source n) keep = target n :: chosen n keep := by
  simp [selected,source,List.zipIdx_cons,seed,chosen]

def Countermodel (n : Nat) (keep : Nat → Bool) : Prop :=
  ∃ b, (relaxed (source n) keep).eval b = true ∧ b (GuardManyChains.first 0) = false ∧
    b (GuardManyChains.last 0) = true ∧ GuardManyChains.restrict b (n+1) = false ∧
    GuardManyChains.restrict b (n+2) = false

private theorem countermodel_iff {n : Nat} (length : 3 ≤ n) {keep : Nat → Bool} (seed : keep 0 = true) :
    Countermodel n keep ↔
      ∃ a, (chosen n keep).eval a = true ∧ a 0 = true ∧ a (n+1) = false ∧ a (n+2) = false := by
  have atSeed : (target n,0) ∈ (source n).zipIdx := by simp [source,List.zipIdx_cons]
  have exactProjection := middle_countermodel (fun r used => (source_shape length r used).1)
    (show ([(n+1,true),(0,true),(n+2,true)],0) ∈ (source n).zipIdx from atSeed) seed
  unfold Countermodel
  rw [show (∃ b, (relaxed (source n) keep).eval b = true ∧ b (GuardManyChains.first 0) = false ∧
      b (GuardManyChains.last 0) = true ∧ GuardManyChains.restrict b (n+1) = false ∧
      GuardManyChains.restrict b (n+2) = false) ↔ _ from exactProjection]
  rw [selected_seed n seed]
  apply exists_congr
  intro a
  constructor
  · rintro ⟨sat,left,right⟩
    simp only [CNF.eval_cons,Bool.and_eq_true] at sat
    refine ⟨sat.2,?_,left,right⟩
    obtain ⟨l,seen,valid⟩ := (Clause.eval_eq_true_iff ..).mp sat.1
    simp only [target,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact (Bool.false_ne_true (left.symm.trans valid)).elim
    · exact valid
    · exact (Bool.false_ne_true (right.symm.trans valid)).elim
  · rintro ⟨back,on,left,right⟩
    exact ⟨by simp [target,CNF.eval_cons,Clause.eval_cons,Literal.eval,on,back],left,right⟩

theorem fewer_chains_fail {n : Nat} (length : 3 ≤ n) {keep : Nat → Bool} (seed : keep 0 = true)
    (few : (chosen n keep).length < 2*n) : Countermodel n keep :=
  (countermodel_iff length seed).mpr (proper_support (chosen_sub n keep) few)

theorem exact_support_threshold {n : Nat} (length : 3 ≤ n) {keep : Nat → Bool}
    (seed : keep 0 = true) : Countermodel n keep ↔ (chosen n keep).length < 2*n := by
  refine ⟨fun has => ?_,fewer_chains_fail length seed⟩
  by_contra notFew
  let indexed := (support n).zipIdx 1
  let test : Clause Nat × Nat → Bool := fun p => keep p.2
  have whole : indexed.length = 2*n := by simp [indexed,support_length]
  have covered : (indexed.filter test).length = indexed.length := by
    have atMost := List.length_filter_le (p := test) (l := indexed)
    have enough : 2*n ≤ (indexed.filter test).length := by
      simpa [chosen,indexed,test] using (Nat.le_of_not_gt notFew)
    omega
  have retained : indexed.filter test = indexed :=
    List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp covered)
  have all : chosen n keep = support n := by
    change (indexed.filter test).map Prod.fst = _
    rw [retained]
    exact List.zipIdx_map_fst 1 (support n)
  obtain ⟨a,sat,on,_,_⟩ := (countermodel_iff length seed).mp has
  rw [all] at sat
  exact Bool.false_ne_true (((support_exact length a).mp sat).symm.trans on)

theorem all_chains_succeed {n : Nat} (length : 3 ≤ n) :
    ¬ Countermodel n (fun _ => true) := by
  have all : chosen n (fun _ => true) = support n := by simp [chosen,List.zipIdx_map_fst]
  rw [exact_support_threshold length rfl,all,support_length]
  exact Nat.lt_irrefl _

private theorem source_model {n : Nat} (length : 3 ≤ n) :
    ∃ a, (source n).eval a = true ∧ a 0 = false := by
  let a : Nat → Bool := fun v => decide (v = n+1)
  have off : a 0 = false := by simp [a]
  have tail := (support_exact length a).mpr off
  refine ⟨a,?_,off⟩
  simp [source,target,CNF.eval_cons,Clause.eval_cons,Literal.eval,a,tail]

theorem phase_replay {n : Nat} (length : 3 ≤ n) :
    phaseSolve (GuardManyChains.encode (source n)).1 (GuardManyChains.original 0) false = true ∧
    phaseSolve (GuardManyChains.encode (source n)).1 (GuardManyChains.original 0) true = false := by
  have width (r : Clause Nat) (used : r ∈ source n) := (source_shape length r used).1
  have shaped := (GuardManyChains.encode_shape width).width
  have pivot := common_middle_pending (source_common n)
  constructor
  · obtain ⟨a,model,off⟩ := source_model length
    obtain ⟨b,encoded,projection⟩ := (GuardManyChains.encode_model width a).mp model
    refine (phaseSolve_exact shaped pivot false).mpr ⟨b,?_,encoded⟩
    change GuardManyChains.restrict b 0 = false
    rw [projection]
    exact off
  · cases answer : phaseSolve (GuardManyChains.encode (source n)).1 (GuardManyChains.original 0) true
    · rfl
    · obtain ⟨b,on,model⟩ := (phaseSolve_exact shaped pivot true).mp answer
      have sourceSat := (GuardManyChains.encode_model width (GuardManyChains.restrict b)).mpr ⟨b,model,rfl⟩
      simp only [source,CNF.eval_cons,Bool.and_eq_true] at sourceSat
      exact (Bool.false_ne_true (((support_exact length _).mp sourceSat.2).symm.trans on)).elim

theorem comparison {n : Nat} (length : 3 ≤ n) :
    solve (GuardManyChains.encode (source n)) = none ∧
    CommonPivot.tryCommon (GuardManyChains.encode (source n)).1 = some true := by
  have shape := source_shape length
  have notEmpty : source n ≠ [] := by simp [source]
  refine ⟨Barrier.solve_declines_encoded shape notEmpty,?_⟩
  obtain ⟨b,answer,meaning⟩ := common_middle_decides (fun r seen => (shape r seen).1) notEmpty (source_common n)
  obtain ⟨a,model,_⟩ := source_model length
  have sat : (source n).Satisfiable := ⟨a,model⟩
  rw [meaning.mpr sat] at answer
  exact answer

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Collective.Cycle
