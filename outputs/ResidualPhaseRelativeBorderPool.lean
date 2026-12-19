import ResidualPhaseRelativeBorderSearchNative

/-! Combine projections of disjoint interiors before choosing a binary summary. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Pool

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor
open TwoTerminal (localRows outsideRows)

set_option maxHeartbeats 1400000

def region (f : CNF Nat) (b : Border) : Region := (b,(Search.query f b).2)

def exterior (f : CNF Nat) (b : Border) : CNF Nat := outsideRows f (region f b).2

theorem exterior_scope (f : CNF Nat) (b : Border) : ∀ r ∈ exterior f b, ∀ l ∈ r, l.1 ∈ names b := by
  intro r hr l hl
  obtain ⟨inF,absent⟩ := TwoTerminal.mem_outside.mp hr
  by_contra away
  have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,inF,l.2,hl⟩)
  exact absent l hl (List.mem_filter.mpr ⟨active,by simp [away]⟩)

def feasible (f : CNF Nat) (b : Border) (s : Phase) : Bool := evalTable b s (exterior f b)

theorem feasible_eval (f : CNF Nat) (b : Border) (a : Nat → Bool) :
    feasible f b (phaseOf b a) = (exterior f b).eval a :=
  evalTable_scope_eq (exterior_scope f b) a

def formulas (f : CNF Nat) (b : Border) : List (CNF Nat) := (Search.interiors f b).map (localRows f)

def entry (b : Border) (s : Phase) (parts : List (CNF Nat)) : Option Bool :=
  HullSplit.meet (parts.map fun g => HullSplit.solve (pin g b s))

def answersUsing (f : CNF Nat) (b : Border) (parts : List (CNF Nat)) : Answers :=
  (phases.filter (feasible f b)).map fun s => (s,entry b s parts)

def answers (f : CNF Nat) (b : Border) : Answers := answersUsing f b (formulas f b)

theorem entry_exact {b : Border} {s : Phase} {parts : List (CNF Nat)} {a : Bool}
    (hit : entry b s parts = some a) : a = true ↔ ∀ g ∈ parts, (pin g b s).Satisfiable := by
  unfold entry HullSplit.meet at hit
  split at hit
  · rename_i hasFalse
    obtain rfl := Option.some.inj hit
    obtain ⟨g,hg,ans⟩ := List.mem_map.mp (List.contains_iff_mem.mp hasFalse)
    exact ⟨fun no => (Bool.false_ne_true no).elim,
      fun all => (Bool.false_ne_true ((HullSplit.solve_exact ans).mpr (all g hg))).elim⟩
  · split at hit
    · rename_i allTrue
      obtain rfl := Option.some.inj hit
      refine ⟨fun _ g hg => ?_,fun _ => rfl⟩
      have ans := beq_iff_eq.mp (List.all_eq_true.mp allTrue _ (List.mem_map_of_mem hg))
      exact (HullSplit.solve_exact ans).mp rfl
    · contradiction

theorem entry_total {b : Border} {s : Phase} {parts : List (CNF Nat)}
    (total : ∀ g ∈ parts, (HullSplit.solve (pin g b s)).isSome = true) : (entry b s parts).isSome = true := by
  unfold entry HullSplit.meet
  split
  · rfl
  · rename_i noFalse
    have all : (parts.map (fun g => HullSplit.solve (pin g b s))).all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro ans ha
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp (total g hg)
      cases a
      · exact (noFalse (List.contains_iff_mem.mpr (eq ▸ ha))).elim
      · simp [eq]
    simp [all]

theorem mem_answers {f : CNF Nat} {b : Border} {s : Phase} {a : Option Bool} :
    (s,a) ∈ answers f b ↔ feasible f b s = true ∧ entry b s (formulas f b) = a := by
  simp only [answers,answersUsing,List.mem_map,List.mem_filter,mem_phases,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨t,ht,rfl,ans⟩
    exact ⟨ht,ans⟩
  · rintro ⟨ht,ans⟩
    exact ⟨s,ht,rfl,ans⟩

theorem no_sublist (f : CNF Nat) (b : Border) : (noPhases (answers f b)).Sublist phases := by
  unfold noPhases answers answersUsing
  rw [List.filter_map,List.map_map]
  change (((phases.filter _).filter _).map id).Sublist phases
  rw [List.map_id]
  exact List.filter_sublist.trans List.filter_sublist

def queries (f : CNF Nat) (b : Border) : Nat :=
  (phases.filter (feasible f b)).length * (formulas f b).length

theorem queries_bound (f : CNF Nat) (b : Border) : queries f b ≤ 8 * f.numVars := by
  have count : (phases.filter (feasible f b)).length ≤ 8 :=
    (List.length_filter_le ..).trans (by decide)
  have num : (formulas f b).length ≤ f.numVars := by
    rw [formulas,List.length_map]
    exact Search.interiors_count f b
  exact Nat.mul_le_mul count num

private theorem ready_blocks (f : CNF Nat) (b : Border) :
    Blocks.ready (Search.fuel (Search.query f b)) (Search.query f b) = true := by
  apply List.all_eq_true.mpr
  intro i used
  apply Blocks.check_iff.mpr
  refine ⟨?_,Search.interior_closed used⟩
  rw [Search.fuel,← List.toFinset_card_of_nodup (Blocks.block_unique used)]
  have sub : i.toFinset ⊆ (Blocks.active (Search.query f b)).toFinset := fun _ h =>
    List.mem_toFinset.mpr (Blocks.block_scope used (List.mem_toFinset.mp h))
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

private theorem distinct_of_border {f : CNF Nat} {b : Border} (hb : b ∈ Search.borders f) : Distinct b := by
  obtain ⟨_,xy,yz⟩ := Search.mem_borders.mp hb
  exact ⟨Nat.ne_of_lt xy,Nat.ne_of_lt (xy.trans yz),Nat.ne_of_lt yz⟩

private theorem planned_iff (k : Nat) (q : Trim.Query) (ready : Blocks.ready k q = true) (a : Nat → Bool) :
    (∃ w, AgreesOutside q.2 w a ∧ q.1.eval w = true) ↔
      (Trim.header q).eval a = true ∧
        ∀ i ∈ Blocks.blocks k q, ∃ w, AgreesOutside i w a ∧ (localRows q.1 i).eval w = true := by
  have agreement := (Blocks.plan_project k q a).symm.trans
    (project_components (fs := Blocks.plan k q) (Blocks.plan_private ready) a)
  rw [← PhaseJoin.Cofactor.project_exact q.1.eval q.2 a,agreement]
  simp only [Blocks.plan,List.all_cons,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map,
    Blocks.piece,PhaseJoin.Cofactor.project.eq_1,PhaseJoin.Cofactor.project_exact]

theorem extends_iff {f : CNF Nat} {b : Border} (hb : b ∈ Search.borders f) (a : Nat → Bool) :
    (∃ w : Nat → Bool, (∀ v ∉ (region f b).2, w v = a v) ∧ f.eval w = true) ↔
      (outsideRows f (region f b).2).eval a = true ∧
      ∀ g ∈ formulas f b, (pin g b (phaseOf b a)).Satisfiable := by
  have fact := planned_iff (Search.fuel (Search.query f b)) (Search.query f b) (ready_blocks f b) a
  refine fact.trans ?_
  simp only [formulas,List.forall_mem_map]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have used : (b,i) ∈ Search.regions f := Search.mem_regions.mpr ⟨hb,hi⟩
  have closed := (Search.region_spec used).1
  exact (local_extends closed a).symm

theorem satisfiable_iff {f : CNF Nat} {b : Border} (hb : b ∈ Search.borders f) :
    f.Satisfiable ↔ ∃ s, feasible f b s = true ∧ ∀ g ∈ formulas f b, (pin g b s).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨outside,localModel⟩ := (extends_iff hb a).mp ⟨a,fun _ _ => rfl,model⟩
    exact ⟨phaseOf b a,(feasible_eval f b a).trans outside,localModel⟩
  · rintro ⟨s,outside,each⟩
    let a := patch b (fun _ => false) s
    have phase : phaseOf b a = s := phase_patch (distinct_of_border hb) s _
    have model : (exterior f b).eval a = true := by rwa [← feasible_eval,phase]
    obtain ⟨w,_,valid⟩ := (extends_iff hb a).mpr ⟨model,by rwa [phase]⟩
    exact ⟨w,valid⟩

def verdict (rs : List (Option Bool)) : Option Bool :=
  if rs.contains (some true) then some true else if rs.all (· == some false) then some false else none

def decideAt (f : CNF Nat) (b : Border) : Option Bool := verdict ((answers f b).map Prod.snd)

theorem decideAt_exact {f : CNF Nat} {b : Border} (hb : b ∈ Search.borders f) {x : Bool}
    (hit : decideAt f b = some x) : x = true ↔ f.Satisfiable := by
  unfold decideAt verdict at hit
  split at hit
  · rename_i hasTrue
    obtain rfl := Option.some.inj hit
    obtain ⟨⟨s,y⟩,hs,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hasTrue)
    change y = some true at eq
    subst y
    obtain ⟨feas,done⟩ := mem_answers.mp hs
    exact ⟨fun _ => (satisfiable_iff hb).mpr ⟨s,feas,(entry_exact done).mp rfl⟩,fun _ => rfl⟩
  · split at hit
    · rename_i allFalse
      obtain rfl := Option.some.inj hit
      refine ⟨fun bad => (Bool.false_ne_true bad).elim,fun sat => ?_⟩
      obtain ⟨s,feas,each⟩ := (satisfiable_iff hb).mp sat
      let result := entry b s (formulas f b)
      have inTable : (s,result) ∈ answers f b := mem_answers.mpr ⟨feas,rfl⟩
      have no : result = some false := beq_iff_eq.mp (List.all_eq_true.mp allFalse _ (List.mem_map_of_mem inTable))
      exact (entry_exact no).mpr each
    · contradiction

theorem decideAt_total {f : CNF Nat} {b : Border} (ready : Ready (answers f b)) : (decideAt f b).isSome = true := by
  unfold decideAt verdict
  split
  · rfl
  · rename_i noTrue
    have all : ((answers f b).map Prod.snd).all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨⟨s,y⟩,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp (ready _ hy)
      change y = some v at eq
      cases v
      · exact beq_iff_eq.mpr eq
      · exact (noTrue (List.contains_iff_mem.mpr (eq ▸ hx))).elim
    simp [all]

def decisions (f : CNF Nat) : List (Option Bool) := (Search.borders f).map (decideAt f)

def solve (f : CNF Nat) : Option Bool := ((decisions f).find? Option.isSome).join

theorem solve_exact {f : CNF Nat} {x : Bool} (hit : solve f = some x) : x = true ↔ f.Satisfiable := by
  unfold solve at hit
  cases h : (decisions f).find? Option.isSome with
  | none => simp [h] at hit
  | some z =>
    have picked := List.mem_of_find?_eq_some h
    have eq : z = some x := by simpa [h] using hit
    obtain ⟨b,hb,found⟩ := List.mem_map.mp (eq ▸ picked)
    exact decideAt_exact hb found

theorem solve_complete {f : CNF Nat} {b : Border} (hb : b ∈ Search.borders f) {x : Bool}
    (hit : decideAt f b = some x) : (solve f).isSome = true := by
  unfold solve
  cases h : (decisions f).find? Option.isSome with
  | none =>
    have used : some x ∈ decisions f := hit ▸ List.mem_map_of_mem (f := decideAt f) hb
    exact ((List.find?_eq_none.mp h) _ used rfl).elim
  | some z => simpa only [Option.join_some] using List.find?_some (p := Option.isSome) h

def solveAfterSearch (f : CNF Nat) : Option Bool :=
  let g := Search.run f
  (HullSplit.solve g).orElse (fun _ => solve g)

theorem solveAfterSearch_exact {f : CNF Nat} {x : Bool} (hit : solveAfterSearch f = some x) :
    x = true ↔ f.Satisfiable := by
  let g := Search.run f
  change (HullSplit.solve g).orElse (fun _ => solve g) = some x at hit
  have atFixed : x = true ↔ g.Satisfiable := by
    cases h : HullSplit.solve g with
    | none => exact solve_exact (by simpa [h] using hit)
    | some y => exact HullSplit.solve_exact (h.trans (by simpa [h] using hit))
  exact atFixed.trans (Search.run_invariants f).1

def minimum (f : CNF Nat) (b : Border) : Option (CNF Nat) := Minimum.choose b (answers f b)

theorem minimum_sound {f : CNF Nat} {b : Border} {g : CNF Nat} (hit : minimum f b = some g) :
    Ready (answers f b) ∧ WidthTwo b g ∧ Represents b (answers f b) g := Minimum.choose_sound (no_sublist f b) hit

theorem minimum_optimal {f : CNF Nat} {b : Border} (ready : Ready (answers f b)) {g : CNF Nat}
    (width : WidthTwo b g) (rep : Represents b (answers f b) g) :
    ∃ out, minimum f b = some out ∧ Minimum.bits out ≤ Minimum.bits g :=
  Minimum.choose_optimal (no_sublist f b) ready width rep

theorem replacement {f : CNF Nat} {b : Border} {g : CNF Nat} (hb : b ∈ Search.borders f)
    (hit : minimum f b = some g) (a : Nat → Bool) :
    (outsideRows f (region f b).2 ++ g : CNF Nat).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ (region f b).2, w v = a v) ∧ f.eval w = true := by
  rw [CNF.eval_append,Bool.and_eq_true,extends_iff hb]
  apply and_congr_right
  intro exterior
  have yes : feasible f b (phaseOf b a) = true := (feasible_eval f b a).trans exterior
  have ⟨ready,width,rep⟩ := minimum_sound hit
  cases h : entry b (phaseOf b a) (formulas f b) with
  | none => have impossible := ready _ (mem_answers.mpr ⟨yes,h⟩); contradiction
  | some bit =>
    have exactAt := rep _ _ (mem_answers.mpr ⟨yes,h⟩)
    rw [evalTable_eq width a] at exactAt
    rw [exactAt,entry_exact h]

def reduce (f : CNF Nat) (b : Border) : Option (CNF Nat) := (minimum f b).bind (Minimum.cap f (region f b))

theorem reduce_iff {f : CNF Nat} {b : Border} : (reduce f b).isSome = true ↔
    Ready (answers f b) ∧ ∃ g, WidthTwo b g ∧ Represents b (answers f b) g ∧
      Minimum.bits g ≤ Minimum.bits (localRows f (region f b).2) := by
  constructor
  · unfold reduce
    cases hit : minimum f b with
    | none => simp
    | some g =>
      intro accepted
      have cheap : Minimum.bits g ≤ Minimum.bits (localRows f (region f b).2) := by
        by_contra no
        simp [Minimum.cap,no] at accepted
      have ⟨ready,width,rep⟩ := minimum_sound hit
      exact ⟨ready,g,width,rep,cheap⟩
  · rintro ⟨ready,g,width,rep,cheap⟩
    obtain ⟨out,hit,minimal⟩ := minimum_optimal ready width rep
    simp [reduce,hit,Minimum.cap,minimal.trans cheap]

theorem decideAt_of_reduction {f : CNF Nat} {b : Border} (hit : (reduce f b).isSome = true) :
    (decideAt f b).isSome = true := decideAt_total (reduce_iff.mp hit).1

theorem reduce_exact {f out : CNF Nat} {b : Border} (hb : b ∈ Search.borders f)
    (hit : reduce f b = some out) (a : Nat → Bool) :
    (out.eval a = true ↔ ∃ w : Nat → Bool, (∀ v ∉ (region f b).2, w v = a v) ∧ f.eval w = true) ∧
      Minimum.bits out ≤ Minimum.bits f := by
  obtain ⟨g,found,capped⟩ := Option.bind_eq_some_iff.mp hit
  unfold Minimum.cap at capped
  split at capped
  · rename_i fits
    obtain rfl := (Option.some.inj capped).symm
    refine ⟨replacement hb found a,?_⟩
    let inside := (region f b).2
    change Minimum.bits g ≤ Minimum.bits (localRows f inside) at fits
    have partition := List.filter_append_perm (TwoTerminal.touches inside) f
    have encoded := (partition.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encRow)).length_eq
    change Minimum.bits (localRows f inside ++ outsideRows f inside) = Minimum.bits f at encoded
    rw [← encoded,Minimum.append_bits (outsideRows f inside) g,
      Minimum.append_bits (localRows f inside) (outsideRows f inside)]
    omega
  · contradiction

def offers (f : CNF Nat) : List (Option (CNF Nat)) := (Search.borders f).map (reduce f)

theorem offers_bound (f : CNF Nat) : (offers f).length ≤ f.numVars ^ 3 := by
  rw [offers,List.length_map]
  exact Search.borders_count f

def detect (f : CNF Nat) : Option (CNF Nat) := ((offers f).find? Option.isSome).join

theorem detect_spec {f out : CNF Nat} (hit : detect f = some out) :
    ∃ b ∈ Search.borders f, reduce f b = some out := by
  unfold detect at hit
  cases h : (offers f).find? Option.isSome with
  | none => simp [h] at hit
  | some a =>
    have entry := List.mem_of_find?_eq_some h
    have eq : a = some out := by simpa [h] using hit
    exact List.mem_map.mp (eq ▸ entry)

theorem detect_complete {f out : CNF Nat} {b : Border} (listed : b ∈ Search.borders f)
    (hit : reduce f b = some out) : (detect f).isSome = true := by
  unfold detect
  cases h : (offers f).find? Option.isSome with
  | none =>
    have used : some out ∈ offers f := hit ▸ List.mem_map_of_mem (f := reduce f) listed
    exact ((List.find?_eq_none.mp h) _ used rfl).elim
  | some a => simpa only [Option.join_some] using List.find?_some (p := Option.isSome) h

theorem detect_sat {f out : CNF Nat} (hit : detect f = some out) : out.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨b,listed,accepted⟩ := detect_spec hit
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,yes⟩ := (reduce_exact listed accepted a).1.mp model
    exact ⟨w,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(reduce_exact listed accepted a).1.mpr ⟨a,fun _ _ => rfl,yes⟩⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.Pool
