import BinaryCoreBarrier
import Mathlib.Data.Fintype.BigOperators

/-! On disjoint positive clauses, an exact union of majority-closed phases
    can be replaced by products of local binary clauses. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover

open Cslib.Logic.PL BoundaryStates
open scoped BigOperators

abbrev Assignment (n k : Nat) := Fin n × Fin k → Bool
abbrev Word (n k : Nat) := Fin n → Fin k
abbrev Box (n k : Nat) := Fin n → Finset (Fin k)

def goal {n k : Nat} (a : Assignment n k) : Prop := ∀ i, ∃ j, a (i,j) = true

def hits {n k : Nat} (b : Box n k) (a : Assignment n k) : Prop :=
  ∀ i, ∃ j ∈ b i, a (i,j) = true

def bounded {n k : Nat} (b : Box n k) : Prop := ∀ i, (b i).card ≤ 2

def boxWords {n k : Nat} (b : Box n k) : Finset (Word n k) := Fintype.piFinset b

def oneHot {n k : Nat} (w : Word n k) : Assignment n k := fun p => decide (p.2 = w p.1)

theorem oneHot_goal {n k : Nat} (w : Word n k) : goal (oneHot w) :=
  fun i => ⟨w i, by simp [oneHot]⟩

theorem hits_oneHot {n k : Nat} (b : Box n k) (w : Word n k) :
    hits b (oneHot w) ↔ w ∈ boxWords b := by
  rw [boxWords,Fintype.mem_piFinset]
  simp [hits,oneHot]

theorem hits_goal {n k : Nat} {b : Box n k} {a : Assignment n k} (model : hits b a) :
    goal a := fun i => let ⟨j,_,on⟩ := model i; ⟨j,on⟩

theorem small_block {n k : Nat} {R : Assignment n k → Prop} (closed : MajorityClosed R)
    (below : ∀ a, R a → goal a) (i : Fin n) :
    ∃ s : Finset (Fin k), s.card ≤ 2 ∧ ∀ a, R a → ∃ j ∈ s, a (i,j) = true := by
  classical
  let pins : List (Binding (Fin n × Fin k)) := (List.finRange k).map fun j => ((i,j),false)
  by_contra absent
  have tests : PairTests R pins := by
    intro reads two contained
    let names := (reads.map fun l => l.1.2).toFinset
    have few : names.card ≤ 2 :=
      (by simpa [names] using List.toFinset_card_le (reads.map fun l => l.1.2) :
        names.card ≤ reads.length).trans two
    by_contra fail
    apply absent
    refine ⟨names,few,fun a model => ?_⟩
    by_contra noHit
    apply fail
    refine ⟨a,model,fun l used => ?_⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (contained l used)
    have mem : j ∈ names := List.mem_toFinset.mpr (List.mem_map_of_mem used)
    exact Bool.eq_false_of_not_eq_true (fun on => noHit ⟨j,mem,on⟩)
  obtain ⟨a,yes,zero⟩ := extendFromPairTests R closed pins tests
  obtain ⟨j,on⟩ := below a yes i
  have off : a (i,j) = false :=
    zero ((i,j),false) (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  exact Bool.false_ne_true (off.symm.trans on)

theorem phase_box {n k : Nat} {R : Assignment n k → Prop} (closed : MajorityClosed R)
    (below : ∀ a, R a → goal a) :
    ∃ b : Box n k, bounded b ∧ ∀ a, R a → hits b a := by
  classical
  choose b small cert using small_block closed below
  exact ⟨b,small,fun a model i => cert i a model⟩

theorem box_family_exact {n k : Nat} {P : Type} (boxes : P → Box n k)
    (covers : ∀ w : Word n k, ∃ p, w ∈ boxWords (boxes p)) (a : Assignment n k) :
    (∃ p, hits (boxes p) a) ↔ goal a := by
  constructor
  · rintro ⟨p,works⟩
    exact hits_goal works
  · intro yes
    classical
    choose w on using yes
    obtain ⟨p,hp⟩ := covers w
    exact ⟨p,fun i => ⟨w i,Fintype.mem_piFinset.mp hp i,on i⟩⟩

theorem replace_phases {n k : Nat} {P : Type} (phases : P → Assignment n k → Prop)
    (closed : ∀ p, MajorityClosed (phases p))
    (exact : ∀ a, (∃ p, phases p a) ↔ goal a) :
    ∃ boxes : P → Box n k, (∀ p, bounded (boxes p)) ∧
      (∀ p a, phases p a → hits (boxes p) a) ∧
      ∀ a, (∃ p, hits (boxes p) a) ↔ goal a := by
  classical
  have each (p : P) := phase_box (closed p) (fun a yes => (exact a).mp ⟨p,yes⟩)
  choose boxes small keeps using each
  refine ⟨boxes,small,keeps,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨p,yes⟩
    exact hits_goal yes
  · intro yes
    obtain ⟨p,model⟩ := (exact a).mpr yes
    exact ⟨p,keeps p a model⟩

def rows {n k : Nat} (b : Box n k) : CNF (Fin n × Fin k) :=
  (List.finRange n).map fun i => ((List.finRange k).filter (fun j => j ∈ b i)).map fun j => ((i,j),true)

theorem rows_exact {n k : Nat} (b : Box n k) (a : Assignment n k) :
    (rows b).eval a = true ↔ hits b a := by
  rw [CNF.eval_eq_true_iff]
  simp [rows,hits,Clause.eval_eq_true_iff]

theorem rows_binary {n k : Nat} {b : Box n k} (small : bounded b) :
    ∀ r ∈ rows b, r.length ≤ 2 := by
  intro r seen
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
  let js := (List.finRange k).filter (fun j => j ∈ b i)
  have unique : js.Nodup := (List.nodup_finRange k).filter _
  have same : js.toFinset = b i := by ext j; simp [js]
  rw [List.length_map,← List.toFinset_card_of_nodup unique,same]
  exact small i

theorem rows_count {n k : Nat} (b : Box n k) : (rows b).length = n := by simp [rows]

theorem binary_bank_iff_box_cover {n k : Nat} {P : Type} :
    (∃ phases : P → CNF (Fin n × Fin k),
      (∀ p r, r ∈ phases p → r.length ≤ 2) ∧
      ∀ a, (∃ p, (phases p).eval a = true) ↔ goal a) ↔
    (∃ boxes : P → Box n k, (∀ p, bounded (boxes p)) ∧
      ∀ w : Word n k, ∃ p, w ∈ boxWords (boxes p)) := by
  constructor
  · rintro ⟨bank,small,meaning⟩
    obtain ⟨boxes,limits,_,exact⟩ := replace_phases (fun p a => (bank p).eval a = true)
      (fun p => BinaryCoreSummary.widthTwo_majority _ (small p)) meaning
    refine ⟨boxes,limits,fun w => ?_⟩
    obtain ⟨p,yes⟩ := (exact _).mpr (oneHot_goal w)
    exact ⟨p,(hits_oneHot _ _).mp yes⟩
  · rintro ⟨boxes,small,covers⟩
    exact ⟨fun p => rows (boxes p),fun p => rows_binary (small p),fun a => by
      simpa only [rows_exact] using box_family_exact boxes covers a⟩

theorem word_box_bound {n k : Nat} {b : Box n k} (small : bounded b) :
    (boxWords b).card ≤ 2^n := by
  rw [boxWords,Fintype.card_piFinset]
  calc
    (∏ i, (b i).card) ≤ ∏ _ : Fin n, 2 := Finset.prod_le_prod (fun i _ => small i)
    _ = 2^n := by simp

theorem phase_count_lower {n k : Nat} {P : Type} [Fintype P]
    {phases : P → Assignment n k → Prop} (closed : ∀ p, MajorityClosed (phases p))
    (exact : ∀ a, (∃ p, phases p a) ↔ goal a) : k^n ≤ Fintype.card P * 2^n := by
  classical
  obtain ⟨boxes,small,_,meaning⟩ := replace_phases phases closed exact
  have cover : (Finset.univ : Finset (Word n k)) ⊆ Finset.univ.biUnion (fun p => boxWords (boxes p)) := by
    intro word _
    obtain ⟨p,hit⟩ := (meaning _).mpr (oneHot_goal word)
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,(hits_oneHot _ _).mp hit⟩
  have lower := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul (Finset.univ : Finset P) (fun p => boxWords (boxes p))
      (2^n) (fun p _ => word_box_bound (small p)))
  simpa using lower

theorem two_choices_one_box (n : Nat) :
    ∃ b : Box n 2, bounded b ∧ ∀ w : Word n 2, w ∈ boxWords b := by
  refine ⟨fun _ => Finset.univ,fun _ => by simp,fun _ => ?_⟩
  simp [boxWords]

def half (j : Fin 4) : Bool := decide (2 ≤ j.val)

theorem four_choices_cover (n : Nat) :
    ∃ boxes : (Fin n → Bool) → Box n 4, (∀ p, bounded (boxes p)) ∧
      ∀ w : Word n 4, ∃ p, w ∈ boxWords (boxes p) := by
  refine ⟨fun p i => Finset.univ.filter (fun j => half j = p i),fun p i => ?_,fun w => ?_⟩
  · change (Finset.univ.filter (fun j : Fin 4 => half j = p i)).card ≤ 2
    cases p i <;> decide
  · exact ⟨fun i => half (w i),by simp [boxWords,Fintype.mem_piFinset]⟩

theorem four_choices_lower {n : Nat} {P : Type} [Fintype P]
    {phases : P → Assignment n 4 → Prop} (closed : ∀ p, MajorityClosed (phases p))
    (exact : ∀ a, (∃ p, phases p a) ↔ goal a) : 2^n ≤ Fintype.card P := by
  have h := phase_count_lower closed exact
  have eq : (4 : Nat)^n = 2^n * 2^n := by rw [← mul_pow]; rfl
  rw [eq] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

def factorCheck (n k : Nat) (allowed : Fin n → Fin k → Bool) : Bool :=
  (List.finRange n).all fun i => (List.finRange k).any (allowed i)

theorem factorCheck_exact {n k : Nat} (allowed : Fin n → Fin k → Bool) :
    factorCheck n k allowed = true ↔
      ∃ a : Assignment n k, goal a ∧ ∀ i j, a (i,j) = true → allowed i j = true := by
  simp only [factorCheck,List.all_eq_true,List.any_eq_true,List.mem_finRange,true_and,forall_const]
  constructor
  · intro witnesses
    refine ⟨fun p => allowed p.1 p.2,witnesses,fun _ _ eq => eq⟩
  · rintro ⟨a,holds,only⟩ i
    obtain ⟨j,on⟩ := holds i
    exact ⟨j,only i j on⟩

def candidates (k : Nat) : List (List (Fin k)) :=
  [] :: ((List.finRange k).map fun j => [j]) ++
    ((List.finRange k).flatMap fun j => (List.finRange k).map fun l => [j,l])

theorem candidates_spec {k : Nat} (s : List (Fin k)) :
    s ∈ candidates k ↔ s.length ≤ 2 := by
  rcases s with _ | ⟨j, _ | ⟨l, _ | ⟨r,tail⟩⟩⟩ <;> simp [candidates]

theorem candidates_count (k : Nat) : (candidates k).length = 1+k+k*k := by
  simp [candidates,List.length_flatMap,List.map_const',List.sum_replicate]
  omega

def findShort (k : Nat) (denies : List (Fin k) → Bool) : Option (List (Fin k)) :=
  (candidates k).find? denies

theorem findShort_computes {n k : Nat} {R : Assignment n k → Prop}
    (closed : MajorityClosed R) (below : ∀ a, R a → goal a) (i : Fin n)
    (denies : List (Fin k) → Bool)
    (oracle : ∀ s, denies s = true ↔ ¬ ∃ a, R a ∧ ∀ j ∈ s, a (i,j) = false) :
    ∃ s, findShort k denies = some s ∧ s.length ≤ 2 ∧
      ∀ a, R a → ∃ j ∈ s, a (i,j) = true := by
  classical
  obtain ⟨box,small,valid⟩ := small_block closed below i
  have someYes : denies box.toList = true := (oracle _).mpr (by
    rintro ⟨a,model,off⟩
    obtain ⟨j,used,on⟩ := valid a model
    exact Bool.false_ne_true ((off j (Finset.mem_toList.mpr used)).symm.trans on))
  match found : findShort k denies with
  | none =>
      have no := List.find?_eq_none.mp found box.toList
        ((candidates_spec _).mpr (by simpa using small))
      simp [someYes] at no
  | some s =>
      have used := List.mem_of_find?_eq_some found
      have yes := List.find?_some found
      refine ⟨s,rfl,(candidates_spec _).mp used,fun a model => ?_⟩
      by_contra noHit
      apply (oracle _).mp yes
      refine ⟨a,model,fun j used => Bool.eq_false_of_not_eq_true (fun on => noHit ⟨j,used,on⟩)⟩

theorem block_queries (n k : Nat) :
    ((List.finRange n).flatMap (fun _ => candidates k)).length = n * (1+k+k*k) := by
  simp [List.length_flatMap,candidates_count,List.map_const',List.sum_replicate]

theorem factorCheck_queries (n k : Nat) :
    ((List.finRange n).flatMap (fun i => (List.finRange k).map (fun j => (i,j)))).length = n*k := by
  simp [List.length_flatMap,List.map_const',List.sum_replicate]

theorem ternary_two_blocks_lower {P : Type} [Fintype P] {phases : P → Assignment 2 3 → Prop}
    (closed : ∀ p, MajorityClosed (phases p))
    (exact : ∀ a, (∃ p, phases p a) ↔ goal a) : 3 ≤ Fintype.card P := by
  have h := phase_count_lower closed exact
  change 9 ≤ Fintype.card P * 4 at h
  omega

theorem ternary_two_blocks_cover :
    ∃ boxes : Fin 3 → Box 2 3, (∀ p, bounded (boxes p)) ∧
      ∀ w : Word 2 3, ∃ p, w ∈ boxWords (boxes p) := by
  refine ⟨fun p _ => Finset.univ.erase p,fun p _ => ?_,fun w => ?_⟩
  · simp [Finset.card_erase_of_mem]
  · have miss : ∃ p : Fin 3, ∀ i, w i ≠ p := by
      have card : ((Finset.univ : Finset (Fin 2)).image w).card ≤ 2 :=
        Finset.card_image_le.trans (by simp)
      have proper : (Finset.univ : Finset (Fin 2)).image w ≠ Finset.univ := by
        intro eq
        rw [eq] at card
        simp at card
      by_contra none
      apply proper
      ext p
      simp only [Finset.mem_univ,iff_true]
      by_contra missing
      exact none ⟨p,fun i eq => missing (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)⟩
    obtain ⟨p,missing⟩ := miss
    exact ⟨p,by simpa [boxWords,Fintype.mem_piFinset] using missing⟩

abbrev SplitNames (n : Nat) := (Fin n × Fin 4) ⊕ Fin n

def splitBlock {n : Nat} (i : Fin n) : CNF (SplitNames n) :=
  [[(.inl (i,0),true),(.inl (i,1),true),(.inr i,true)],
   [(.inr i,false),(.inl (i,2),true),(.inl (i,3),true)]]

def splitInput (n : Nat) : CNF (SplitNames n) := (List.finRange n).flatMap splitBlock

theorem splitInput_width (n : Nat) :
    ∀ r ∈ splitInput n, r.length = 3 := by
  intro r hr
  obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp hr
  simp [splitBlock] at hr
  rcases hr with rfl | rfl <;> rfl

theorem splitInput_count (n : Nat) : (splitInput n).length = 2*n := by
  simp [splitInput,splitBlock,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

private theorem splitBlock_eval {n : Nat} (i : Fin n) (a : Assignment n 4) (p : Fin n → Bool) :
    (splitBlock i).eval (Sum.elim a p) = true ↔
      (a (i,0) = true ∨ a (i,1) = true ∨ p i = true) ∧
      (p i = false ∨ a (i,2) = true ∨ a (i,3) = true) := by
  simp [splitBlock,CNF.eval_cons,Clause.eval_cons,Bool.or_eq_true,Bool.and_eq_true]

private theorem any_four {n : Nat} (i : Fin n) (a : Assignment n 4) :
    (∃ j, a (i,j) = true) ↔ a (i,0) = true ∨ a (i,1) = true ∨
      a (i,2) = true ∨ a (i,3) = true := by
  constructor
  · rintro ⟨j,on⟩
    fin_cases j <;> simp_all
  · rintro (on | on | on | on)
    · exact ⟨0,on⟩
    · exact ⟨1,on⟩
    · exact ⟨2,on⟩
    · exact ⟨3,on⟩

private theorem splitInput_eval {n : Nat} (a : Assignment n 4) (p : Fin n → Bool) :
    (splitInput n).eval (Sum.elim a p) = true ↔
      ∀ i, (splitBlock i).eval (Sum.elim a p) = true := by
  simp [splitInput,CNF.eval_eq_true_iff,List.mem_flatMap]
  exact ⟨fun all i c used => all c i used,fun all c i used => all i c used⟩

theorem splitInput_projects {n : Nat} (a : Assignment n 4) :
    (∃ p : Fin n → Bool, (splitInput n).eval (Sum.elim a p) = true) ↔ goal a := by
  constructor
  · rintro ⟨p,hp⟩ i
    exact (any_four i a).mpr ((splitGuardedClause ..).mp ⟨p i,
      (splitBlock_eval i a p).mp ((splitInput_eval a p).mp hp i)⟩)
  · intro valid
    classical
    have localPhase (i : Fin n) := (splitGuardedClause ..).mpr ((any_four i a).mp (valid i))
    choose p hp using localPhase
    exact ⟨p,(splitInput_eval a p).mpr (fun i => (splitBlock_eval i a p).mpr (hp i))⟩

theorem actual_split_requires_phases {n : Nat} {P : Type} [Fintype P]
    {bank : P → CNF (Fin n × Fin 4)} (small : ∀ p r, r ∈ bank p → r.length ≤ 2)
    (exact : ∀ a, (∃ p, (bank p).eval a = true) ↔
      (∃ p : Fin n → Bool, (splitInput n).eval (Sum.elim a p) = true)) :
    2^n ≤ Fintype.card P :=
  four_choices_lower (fun p => BinaryCoreSummary.widthTwo_majority _ (small p))
    (fun a => (exact a).trans (splitInput_projects a))

theorem actual_split_attains_bound (n : Nat) :
    ∃ bank : (Fin n → Bool) → CNF (Fin n × Fin 4), (∀ p r, r ∈ bank p → r.length ≤ 2) ∧
      ∀ a, (∃ p, (bank p).eval a = true) ↔
        (∃ p : Fin n → Bool, (splitInput n).eval (Sum.elim a p) = true) := by
  obtain ⟨bank,small,exact⟩ := (binary_bank_iff_box_cover
    (n := n) (k := 4) (P := Fin n → Bool)).mpr (four_choices_cover n)
  exact ⟨bank,small,fun a => (exact a).trans (splitInput_projects a).symm⟩

theorem split_factorCheck_exact {n : Nat} (allowed : Fin n → Fin 4 → Bool) :
    factorCheck n 4 allowed = true ↔ ∃ a : Assignment n 4, (∃ p : Fin n → Bool,
      (splitInput n).eval (Sum.elim a p) = true) ∧ ∀ i j, a (i,j) = true → allowed i j = true := by
  simp only [splitInput_projects,factorCheck_exact]

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover

