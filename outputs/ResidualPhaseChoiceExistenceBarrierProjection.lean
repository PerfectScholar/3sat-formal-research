import ResidualPhaseChoiceExistenceBarrier

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier

open Cslib.Logic.PL
open ChoicePair (Domain State Model offer allowed others options restrict)
open BinaryAffine (Lit boundary summary)
open BoundaryStates (Fits)

theorem pivot_literal (i : Fin 3) : (i.val,true) ∈ pivot.1 := by
  have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases slots with h | h | h <;> simp [pivot,h]

theorem pivot_the_only_names {l : Lit} (used : l ∈ pivot.1) : ∃ i : Fin 3, l = (i.val,true) := by
  simp only [pivot,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem rest_scope {f : CNF Nat} {r : Clause Nat} (used : r ∈ rest f) {l : Lit} (hl : l ∈ r) : 3 ≤ l.1 := by
  rcases List.mem_append.mp used with fromLink | fromBody
  · simp only [links,List.mem_cons,List.not_mem_nil,or_false] at fromLink
    rcases fromLink with rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;> decide
  · exact le_trans (by decide : 3 ≤ 6) (body_scope fromBody hl)

theorem trim_eq (f : CNF Nat) :
    ChoiceLeaf.trim (summary binary (boundary (formula f))) (rows f) = rows f := by
  unfold ChoiceLeaf.trim
  conv_rhs => rw [← List.map_id (rows f)]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  apply (ChoiceLeaf.feasible_iff (fun c hc => (binary_width c hc).le) (rows_scope f r hr l hl)).mpr
  rcases List.mem_cons.mp hr with rfl | later
  · obtain ⟨i,rfl⟩ := pivot_the_only_names hl
    exact ⟨fun _ => true,(binary_eval _).mpr (by simp),by simp [Fits]⟩
  · let a (v : Nat) := if v < 3 then false else l.2
    have ok : binary.eval a = true := (binary_eval _).mpr (by intro i; simp [a,i.isLt])
    exact ⟨a,ok,by simp [Fits,a,Nat.not_lt.mpr (rest_scope later hl)]⟩

theorem source_repr (f : CNF Nat) :
    source f = ((rows f).zipIdx,
      ChoicePair.initialRelation (summary binary (boundary (formula f))) (options (rows f).zipIdx)) := by
  rw [source_eq,ChoicePair.start,trim_eq]

theorem source_rows (f : CNF Nat) : (source f).1 = (rows f).zipIdx :=
  congrArg Prod.fst (source_repr f)

theorem source_unique (f : CNF Nat) : ChoicePair.Unique (source f) := ChoicePair.start_unique ..

theorem pivot_mem (f : CNF Nat) : pivot ∈ (source f).1 := by
  rw [source_rows,rows,List.zipIdx_cons]
  exact List.mem_cons_self

theorem source_others (f : CNF Nat) : others (source f).1 pivot = (rest f).zipIdx 1 := by
  rw [source_rows,rows,List.zipIdx_cons]
  change (pivot :: (rest f).zipIdx 1).filter (fun d => d.2 != pivot.2) = (rest f).zipIdx 1
  rw [List.filter_cons]
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  apply List.filter_eq_self.mpr
  intro d hd
  exact bne_iff_ne.mpr (Nat.ne_of_gt (List.le_snd_of_mem_zipIdx hd))

section
attribute [local irreducible] source rows formula summary boundary

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem source_relation {f : CNF Nat} {d e : Domain} (hd : d ∈ (source f).1)
    (he : e ∈ (source f).1) {l k : Lit} (hl : l ∈ d.1) (hk : k ∈ e.1) :
    allowed (source f).2 (offer d l) (offer e k) = true ↔
      ∃ a : Nat → Bool, binary.eval a = true ∧ a l.1 = l.2 ∧ a k.1 = k.2 := by
  let table := summary binary (boundary (formula f))
  let ds := (rows f).zipIdx
  have indexedD : d ∈ (rows f).zipIdx := source_rows f ▸ hd
  have indexedE : e ∈ (rows f).zipIdx := source_rows f ▸ he
  have ls := rows_scope f d.1 (List.fst_mem_of_mem_zipIdx indexedD) l hl
  have ks := rows_scope f e.1 (List.fst_mem_of_mem_zipIdx indexedE) k hk
  have rel : (source f).2 = ChoicePair.initialRelation table (options ds) := congrArg Prod.snd (source_repr f)
  rw [rel]
  have init := ChoicePair.allowed_initialized table (options ds) (offer d l) (offer e k)
  have compat := ChoiceLeaf.compatible_iff (fun r hr => (binary_width r hr).le) ls ks
  constructor
  · intro yes
    obtain ⟨a,good,fit⟩ := compat.mp (init.mp yes).2.2
    exact ⟨a,good,fit _ (by simp),fit _ (by simp)⟩
  · rintro ⟨a,ok,lTrue,kTrue⟩
    have fit : Fits a [l,k] := by simpa [Fits] using And.intro lTrue kTrue
    exact init.mpr ⟨ChoicePair.offer_mem indexedD hl,ChoicePair.offer_mem indexedE hk,compat.mpr ⟨a,ok,fit⟩⟩

end

theorem off_model (f : CNF Nat) : ChoiceLeaf.Models binary (rest f) := by
  obtain ⟨b,h⟩ := AffinePeriodHardness.query_sat f
  let a := extend false false b
  refine ⟨a,(binary_eval a).mpr (fun i off => by
    rw [show a i.val = false from extend_pivot ..] at off
    contradiction),?_⟩
  rw [rest,CNF.eval_append,Bool.and_eq_true_iff,body_eval,extend_shift]
  exact ⟨(links_eval a).mpr (fun i off => by
    rw [show a (i.val+3) = false from extend_guard ..] at off
    contradiction),h⟩

def activate (a : Nat → Bool) (i : Fin 3) (n : Nat) : Bool :=
  if n < 3 then n == i.val else if n = i.val + 3 then true else a n

theorem active_pivot (a : Nat → Bool) (i : Fin 3) : activate a i i.val = true := by
  simp [activate,i.isLt]

theorem active_core (a : Nat → Bool) (i : Fin 3) : binary.eval (activate a i) = true := by
  apply (binary_eval _).mpr
  intro j on
  have same : j.val = i.val := by simpa [activate,j.isLt] using on
  simp [activate,same,show ¬i.val+3 < 3 by omega]

theorem active_keeps {a : Nat → Bool} {i : Fin 3} {n : Nat} (high : 3 ≤ n) (apart : n ≠ i.val+3) :
    activate a i n = a n := by simp [activate,Nat.not_lt.mpr high,apart]

theorem avoid_two_names (u v : Nat) : ∃ i : Fin 3, u ≠ i.val+3 ∧ v ≠ i.val+3 := by
  by_contra no
  have a : ¬(u ≠ 3 ∧ v ≠ 3) := fun pass => no ⟨0,pass⟩
  have b : ¬(u ≠ 4 ∧ v ≠ 4) := fun pass => no ⟨1,pass⟩
  have c : ¬(u ≠ 5 ∧ v ≠ 5) := fun pass => no ⟨2,pass⟩
  omega

theorem projected_always_sat (f : CNF Nat) : Model (project (source f) pivot) := by
  classical
  obtain ⟨a,core,tailModel⟩ := off_model f
  let remaining := others (source f).1 pivot
  have original {d : Domain} (hd : d ∈ remaining) : d ∈ (source f).1 := (List.mem_filter.mp hd).1
  have restRow {d : Domain} (hd : d ∈ remaining) : d.1 ∈ rest f := by
    change d ∈ others (source f).1 pivot at hd
    rw [source_others f] at hd
    exact List.fst_mem_of_mem_zipIdx hd
  have select (j : Nat) : ∃ l : Lit, ∀ d ∈ remaining, d.2 = j → l ∈ d.1 ∧ a l.1 = l.2 := by
    by_cases known : ∃ d ∈ remaining, d.2 = j
    · obtain ⟨d,hd,id⟩ := known
      obtain ⟨l,hl,live⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp tailModel _ (restRow hd))
      refine ⟨l,fun e he eq => ?_⟩
      have same : e = d := ChoicePair.eq_of_id (source_unique f) (original he) (original hd) (eq.trans id.symm)
      exact ⟨same.symm ▸ hl,live⟩
    · exact ⟨(0,false),fun d hd eq => (known ⟨d,hd,eq⟩).elim⟩
  let w (j : Nat) := (select j).choose
  have used (d : Domain) (hd : d ∈ remaining) : w d.2 ∈ d.1 ∧ a (w d.2).1 = (w d.2).2 :=
    (select d.2).choose_spec d hd rfl
  have joint (d : Domain) (hd : d ∈ remaining) (e : Domain) (he : e ∈ remaining) :
      ChoicePair.joint (source f).2 pivot (offer d (w d.2)) (offer e (w e.2)) = true := by
    obtain ⟨i,ld,le⟩ := avoid_two_names (w d.2).1 (w e.2).1
    have left := (source_relation (pivot_mem f) (original hd) (pivot_literal i) (used d hd).1).mpr
      ⟨activate a i,active_core a i,active_pivot a i,(active_keeps (rest_scope (restRow hd) (used d hd).1) ld).trans
        (used d hd).2⟩
    have right := (source_relation (pivot_mem f) (original he) (pivot_literal i) (used e he).1).mpr
      ⟨activate a i,active_core a i,active_pivot a i,(active_keeps (rest_scope (restRow he) (used e he).1) le).trans
        (used e he).2⟩
    exact List.any_eq_true.mpr ⟨(i.val,true),pivot_literal i,Bool.and_eq_true_iff.mpr ⟨left,right⟩⟩
  refine ⟨w,?_⟩
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,hz,yes⟩ := List.any_eq_true.mp (joint d hd d hd)
    exact List.mem_filter.mpr ⟨(used d hd).1,List.any_eq_true.mpr ⟨z,hz,(Bool.and_eq_true_iff.mp yes).1⟩⟩
  · intro p hp q hq _
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    have old := (source_relation (original hd) (original he) (used d hd).1 (used e he).1).mpr
      ⟨a,core,(used d hd).2,(used e he).2⟩
    exact (allowed_constrain ..).mpr ⟨old,joint d hd e he⟩

def PreservesExistence (s : State) : Prop := Model (project s pivot) ↔ Model s

theorem preserves_iff_sat (f : CNF Nat) : PreservesExistence (source f) ↔ f.Satisfiable := by
  have target := projected_always_sat f
  exact ⟨fun known => (source_sat_iff f).mp (known.mp target),
    fun sat => ⟨fun _ => (source_sat_iff f).mpr sat,fun _ => target⟩⟩

theorem source_width (f : CNF Nat) : ∀ d ∈ (source f).1, d.1.length = 3 := by
  intro d hd
  rw [source_rows] at hd
  exact rows_width (List.fst_mem_of_mem_zipIdx hd)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.projected_always_sat
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.preserves_iff_sat
