import ResidualPhaseChoiceNormalizedBarrier

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier

open Cslib.Logic.PL
open ChoicePair (Domain State Model offer allowed others options)
open ExistenceBarrier (binary pivot binary_width binary_eval binary_sat pivot_literal pivot_the_only_names
  activate active_core active_pivot active_keeps avoid_two_names PreservesExistence)
open BinaryAffine (Lit boundary summary)
open BoundaryStates (Fits)

def initial (tail : CNF Nat) : State :=
  ChoicePair.start (BinaryAffine.setup (packet tail)).2 (ChoicePath.remaining (packet tail))

abbrev ThreeRows (tail : CNF Nat) : Prop := ∀ r ∈ tail, r.length = 3
abbrev OutsidePivot (tail : CNF Nat) : Prop := ∀ r ∈ tail, ∀ l ∈ r, 3 ≤ l.1

theorem split_core {tail : CNF Nat} (width : ThreeRows tail) :
    BinaryAffine.binaryCore (packet tail) = binary := by
  have none : (pivot.1 :: tail).filter (fun (r : Clause Nat) => decide (r.length ≤ 2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rcases List.mem_cons.mp hr with rfl | rest
    · decide
    · simp [width r rest]
  unfold BinaryAffine.binaryCore packet
  rw [List.filter_append,none,List.append_nil]
  exact List.filter_eq_self.mpr (fun r hr => by simp [binary_width r hr])

theorem split_rows {tail : CNF Nat} (width : ThreeRows tail) :
    ChoicePath.remaining (packet tail) = pivot.1 :: tail := by
  have none : binary.filter (fun r => decide (2 < r.length)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [binary_width r hr])
  unfold ChoicePath.remaining packet
  rw [List.filter_append,none,List.nil_append]
  apply List.filter_eq_self.mpr
  intro r hr
  rcases List.mem_cons.mp hr with rfl | later
  · decide
  · simp [width r later]

private theorem row_scope (tail : CNF Nat) : ChoiceLeaf.Scoped (boundary (packet tail)) (pivot.1 :: tail) := by
  intro r hr l hl
  exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,l.2,hl⟩))

private theorem start_eq {tail : CNF Nat} (width : ThreeRows tail) :
    initial tail = ChoicePair.start (summary binary (boundary (packet tail))) (pivot.1 :: tail) := by
  simp [initial,BinaryAffine.setup,split_core width,split_rows width]

theorem model_iff {tail : CNF Nat} (width : ThreeRows tail) :
    Model (initial tail) ↔ (packet tail).Satisfiable := by
  rw [start_eq width]
  exact (ChoicePair.start_exact (fun r hr => (binary_width r hr).le) binary_sat (row_scope tail)).trans
    (by simp only [ChoiceLeaf.Models,CNF.Satisfiable,packet,CNF.eval_append,Bool.and_eq_true_iff])

private theorem intact {tail : CNF Nat} (outside : OutsidePivot tail) :
    ChoiceLeaf.trim (summary binary (boundary (packet tail))) (pivot.1 :: tail) = pivot.1 :: tail := by
  unfold ChoiceLeaf.trim
  conv_rhs => rw [← List.map_id (pivot.1 :: tail)]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  apply (ChoiceLeaf.feasible_iff (fun c hc => (binary_width c hc).le) (row_scope tail r hr l hl)).mpr
  rcases List.mem_cons.mp hr with rfl | later
  · obtain ⟨i,rfl⟩ := pivot_the_only_names hl
    exact ⟨fun _ => true,(binary_eval _).mpr (by simp),by simp [Fits]⟩
  · let a (v : Nat) := if v < 3 then false else l.2
    have ok : binary.eval a = true := (binary_eval _).mpr (by intro i; simp [a,i.isLt])
    exact ⟨a,ok,by simp [Fits,a,Nat.not_lt.mpr (outside r later l hl)]⟩

private theorem initial_repr {tail : CNF Nat} (width : ThreeRows tail) (outside : OutsidePivot tail) :
    initial tail = ((pivot.1 :: tail).zipIdx,ChoicePair.initialRelation
      (summary binary (boundary (packet tail))) (options (pivot.1 :: tail).zipIdx)) := by
  rw [start_eq width,ChoicePair.start,intact outside]

theorem domains {tail : CNF Nat} (width : ThreeRows tail) (outside : OutsidePivot tail) :
    (initial tail).1 = (pivot.1 :: tail).zipIdx := congrArg Prod.fst (initial_repr width outside)

theorem domains_unique (tail : CNF Nat) : ChoicePair.Unique (initial tail) := ChoicePair.start_unique ..

theorem has_pivot {tail : CNF Nat} (width : ThreeRows tail) (outside : OutsidePivot tail) :
    pivot ∈ (initial tail).1 := by
  rw [domains width outside,List.zipIdx_cons]
  exact List.mem_cons_self

theorem kept {tail : CNF Nat} (width : ThreeRows tail) (outside : OutsidePivot tail) :
    others (initial tail).1 pivot = tail.zipIdx 1 := by
  rw [domains width outside,List.zipIdx_cons]
  change (pivot :: tail.zipIdx 1).filter (fun d => d.2 != pivot.2) = tail.zipIdx 1
  rw [List.filter_cons]
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  apply List.filter_eq_self.mpr
  intro d hd
  exact bne_iff_ne.mpr (Nat.ne_of_gt (List.le_snd_of_mem_zipIdx hd))

section
attribute [local irreducible] initial packet summary boundary

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem initial_relation {tail : CNF Nat} (width : ThreeRows tail) (outside : OutsidePivot tail)
    {d e : Domain} (hd : d ∈ (initial tail).1) (he : e ∈ (initial tail).1)
    {l k : Lit} (hl : l ∈ d.1) (hk : k ∈ e.1) :
    allowed (initial tail).2 (offer d l) (offer e k) = true ↔
      ∃ a : Nat → Bool, binary.eval a = true ∧ a l.1 = l.2 ∧ a k.1 = k.2 := by
  let table := summary binary (boundary (packet tail))
  let ds := (pivot.1 :: tail).zipIdx
  have indexedD : d ∈ (pivot.1 :: tail).zipIdx := domains width outside ▸ hd
  have indexedE : e ∈ (pivot.1 :: tail).zipIdx := domains width outside ▸ he
  have ls := row_scope tail d.1 (List.fst_mem_of_mem_zipIdx indexedD) l hl
  have ks := row_scope tail e.1 (List.fst_mem_of_mem_zipIdx indexedE) k hk
  have rel : (initial tail).2 = ChoicePair.initialRelation table (options ds) :=
    congrArg Prod.snd (initial_repr width outside)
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

set_option maxHeartbeats 1300000 in
theorem project_of_tail_model {tail : CNF Nat} (width : ThreeRows tail)
    (outside : OutsidePivot tail) (model : ChoiceLeaf.Models binary tail) :
    Model (project (initial tail) pivot) := by
  classical
  obtain ⟨a,core,tailModel⟩ := model
  let remaining := others (initial tail).1 pivot
  have original {d : Domain} (hd : d ∈ remaining) : d ∈ (initial tail).1 := (List.mem_filter.mp hd).1
  have restRow {d : Domain} (hd : d ∈ remaining) : d.1 ∈ tail := by
    change d ∈ others (initial tail).1 pivot at hd
    rw [kept width outside] at hd
    exact List.fst_mem_of_mem_zipIdx hd
  have select (j : Nat) : ∃ l : Lit, ∀ d ∈ remaining, d.2 = j → l ∈ d.1 ∧ a l.1 = l.2 := by
    by_cases known : ∃ d ∈ remaining, d.2 = j
    · obtain ⟨d,hd,id⟩ := known
      obtain ⟨l,hl,live⟩ :=
        (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp tailModel _ (restRow hd))
      refine ⟨l,fun e he eq => ?_⟩
      have same := ChoicePair.eq_of_id (domains_unique tail) (original he) (original hd) (eq.trans id.symm)
      exact ⟨same.symm ▸ hl,live⟩
    · exact ⟨(0,false),fun d hd eq => (known ⟨d,hd,eq⟩).elim⟩
  let w (j : Nat) := (select j).choose
  have used (d : Domain) (hd : d ∈ remaining) : w d.2 ∈ d.1 ∧ a (w d.2).1 = (w d.2).2 :=
    (select d.2).choose_spec d hd rfl
  have p := has_pivot width outside
  have with_pivot (i : Fin 3) (d : Domain) (hd : d ∈ remaining) (fresh : (w d.2).1 ≠ i.val+3) :
      allowed (initial tail).2 (offer pivot (i.val,true)) (offer d (w d.2)) = true :=
    (initial_relation width outside p (original hd) (pivot_literal i) (used d hd).1).mpr
      ⟨activate a i,active_core a i,active_pivot a i,
        (active_keeps (outside d.1 (restRow hd) _ (used d hd).1) fresh).trans (used d hd).2⟩
  have joint (d : Domain) (hd : d ∈ remaining) (e : Domain) (he : e ∈ remaining) :
      ChoicePair.joint (initial tail).2 pivot (offer d (w d.2)) (offer e (w e.2)) = true := by
    obtain ⟨i,ld,le⟩ := avoid_two_names (w d.2).1 (w e.2).1
    exact List.any_eq_true.mpr ⟨(i.val,true),pivot_literal i,
      Bool.and_eq_true_iff.mpr ⟨with_pivot i d hd ld,with_pivot i e he le⟩⟩
  refine ⟨w,?_⟩
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,hz,yes⟩ := List.any_eq_true.mp (joint d hd d hd)
    exact List.mem_filter.mpr ⟨(used d hd).1,List.any_eq_true.mpr ⟨z,hz,(Bool.and_eq_true_iff.mp yes).1⟩⟩
  · intro p hp q hq _
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    have old := (initial_relation width outside (original hd) (original he) (used d hd).1 (used e he).1).mpr
      ⟨a,core,(used d hd).2,(used e he).2⟩
    exact (allowed_constrain ..).mpr ⟨old,joint d hd e he⟩

def source (f : CNF Nat) : State := initial (rest f)

theorem source_sat_iff (f : CNF Nat) : Model (source f) ↔ f.Satisfiable :=
  (model_iff (fun _ h => rest_width h)).trans (formula_sat_iff f)

theorem projected_always_sat (f : CNF Nat) : Model (project (source f) pivot) :=
  project_of_tail_model (fun _ h => rest_width h) (fun _ h _ hl => rest_scope h hl) (off_model f)

theorem preserves_iff_sat (f : CNF Nat) : PreservesExistence (source f) ↔ f.Satisfiable := by
  have target := projected_always_sat f
  exact ⟨fun known => (source_sat_iff f).mp (known.mp target),
    fun sat => ⟨fun _ => (source_sat_iff f).mpr sat,fun _ => target⟩⟩

end CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.project_of_tail_model
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.preserves_iff_sat
