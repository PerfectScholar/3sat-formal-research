import ResidualFourChoiceReplacement

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

open Cslib.Logic.PL

def modelWith {n : Nat} (edges : Edges n) (live : List (Tag n)) (w : Fin n → Choice) : Prop :=
  original edges w ∧ ∀ i, (i,w i) ∈ live

def viable {n : Nat} (edges : Edges n) (live : List (Tag n)) : Prop :=
  ∀ t ∈ live, edges t.1 t.1 t.2 t.2 = true

def otherChoices (old : Choice) : List Choice := choices.filter (· != old)

def options {n : Nat} (live : List (Tag n)) (old : Tag n) : List Choice :=
  (otherChoices old.2).filter fun a => live.contains (old.1,a)

theorem options_exact {n : Nat} (live : List (Tag n)) (old : Tag n) (a : Choice) :
    a ∈ options live old ↔ a ≠ old.2 ∧ (old.1,a) ∈ live := by
  simp [options,otherChoices,mem_choices,and_comm]

def drops {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n) : Bool :=
  let alts := options live old
  !alts.isEmpty && !(obstructs edges live old alts true)

def eraseChoice {n : Nat} (live : List (Tag n)) (old : Tag n) : List (Tag n) :=
  live.filter (· != old)

theorem eraseChoice_mem {n : Nat} (live : List (Tag n)) (old t : Tag n) :
    t ∈ eraseChoice live old ↔ t ∈ live ∧ t ≠ old := by simp [eraseChoice]

theorem model_agrees {n : Nat} {edges : Edges n} {w : Fin n → Choice}
    (model : original edges w) (i j : Fin n) : agrees edges (i,w i) (j,w j) = true := by
  by_cases same : i = j
  · simp [agrees,same]
  · simp [agrees,same,model i j,model j i]

def surroundings {n : Nat} (p : Fin n) (w : Fin n → Choice) : List (Tag n) :=
  ((List.finRange n).filter (· != p)).map fun i => (i,w i)

theorem surroundings_mem {n : Nat} (p : Fin n) (w : Fin n → Choice) (t : Tag n) :
    t ∈ surroundings p w ↔ t.1 ≠ p ∧ t.2 = w t.1 := by
  rw [surroundings,List.mem_map]
  constructor
  · rintro ⟨i,seen,rfl⟩
    exact ⟨by simpa using (List.mem_filter.mp seen).2,rfl⟩
  · rintro ⟨away,same⟩
    exact ⟨t.1,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using away⟩,Prod.ext rfl same.symm⟩

def CoversModels {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n) : Prop :=
  ∀ w, modelWith edges live w → w old.1 = old.2 →
    ∃ a ∈ options live old, ∀ i ≠ old.1, agrees edges (old.1,a) (i,w i) = true

theorem drops_cover {n : Nat} {edges : Edges n} {live : List (Tag n)} {old : Tag n}
    (safe : drops edges live old = true) : CoversModels edges live old := by
  intro w model chosen
  have oldEq : (old.1,w old.1) = old := Prod.ext rfl chosen
  let near := neighbors edges live old
  let ctx := surroundings old.1 w
  have present (i : Fin n) : (i,w i) ∈ near := by
    have agree := model_agrees model.1 old.1 i
    rw [oldEq] at agree
    exact List.mem_filter.mpr ⟨model.2 i,agree⟩
  have below : ctx ⊆ near := by
    intro t used
    have eq := (surroundings_mem ..).mp used
    exact (show (t.1,w t.1) = t from Prod.ext rfl eq.2.symm) ▸ present t.1
  have across : coherent edges ctx := by
    intro t ht u hu
    have et := (surroundings_mem ..).mp ht
    have eu := (surroundings_mem ..).mp hu
    obtain ⟨i,a⟩ := t
    obtain ⟨j,b⟩ := u
    simp only at et eu
    simpa only [et.2,eu.2] using model_agrees model.1 i j
  have supportReady : support edges near ctx = true := by
    apply (support_exact ..).mpr
    intro i
    refine ⟨(i,w i),present i,rfl,fun t ht => ?_⟩
    obtain ⟨j,b⟩ := t
    have exactB := ((surroundings_mem ..).mp ht).2
    change b = w j at exactB
    subst b
    exact model_agrees model.1 i j
  have none : obstructs edges live old (options live old) true = false := by
    have pieces := Bool.and_eq_true_iff.mp safe
    simpa using pieces.2
  obtain ⟨a,acts,keeps⟩ := (no_obstruction_exact ..).mp none ctx below
    (fun t ht => ((surroundings_mem ..).mp ht).1) across supportReady
  exact ⟨a,acts,fun i away => keeps (i,w i) ((surroundings_mem ..).mpr ⟨away,rfl⟩)⟩

theorem eraseChoice_lifts_of_cover {n : Nat} {edges : Edges n} {live : List (Tag n)}
    (legal : viable edges live) {old : Tag n} (covers : CoversModels edges live old)
    {w : Fin n → Choice} (model : modelWith edges live w) :
    ∃ u, modelWith edges (eraseChoice live old) u ∧ ∀ i ≠ old.1, u i = w i := by
  by_cases chosen : w old.1 = old.2
  · obtain ⟨a,acts,keeps⟩ := covers w model chosen
    obtain ⟨different,stillLive⟩ := (options_exact ..).mp acts
    let u (i : Fin n) := if i = old.1 then a else w i
    have link (j : Fin n) (away : j ≠ old.1) :
        edges old.1 j a (w j) = true ∧ edges j old.1 (w j) a = true := by
      have hit := keeps j away
      simpa [agrees,Ne.symm away,Bool.and_eq_true] using hit
    refine ⟨u,⟨?_,?_⟩,fun i hi => ite_eq_right hi⟩
    · intro i j
      by_cases hi : i = old.1 <;> by_cases hj : j = old.1
      · subst i
        subst j
        simpa [u] using legal (old.1,a) stillLive
      · subst i
        simpa [u,hj] using (link j hj).1
      · subst j
        simpa [u,hi] using (link i hi).2
      · simpa [u,hi,hj] using model.1 i j
    · intro i
      apply (eraseChoice_mem ..).mpr
      by_cases hi : i = old.1
      · subst i
        exact ⟨by simpa [u] using stillLive,fun eq => different (by simpa [u] using congrArg Prod.snd eq)⟩
      · exact ⟨by simpa [u,hi] using model.2 i,fun eq => hi (congrArg Prod.fst eq)⟩
  · exact ⟨w,⟨model.1,fun i => (eraseChoice_mem ..).mpr ⟨model.2 i,by
      intro eq
      have same := congrArg Prod.fst eq
      have equal := congrArg Prod.snd eq
      change i = old.1 at same
      exact chosen (same ▸ equal)⟩⟩,fun _ _ => rfl⟩

theorem eraseChoice_lifts {n : Nat} {edges : Edges n} {live : List (Tag n)}
    (legal : viable edges live) {old : Tag n} (safe : drops edges live old = true)
    {w : Fin n → Choice} (model : modelWith edges live w) :
    ∃ u, modelWith edges (eraseChoice live old) u ∧ ∀ i ≠ old.1, u i = w i :=
  eraseChoice_lifts_of_cover legal (drops_cover safe) model

theorem eraseChoice_exact_of_cover {n : Nat} {edges : Edges n} {live : List (Tag n)}
    (legal : viable edges live) {old : Tag n} (covers : CoversModels edges live old) :
    (∃ w, modelWith edges (eraseChoice live old) w) ↔ ∃ w, modelWith edges live w := by
  constructor
  · rintro ⟨a,ok,used⟩
    exact ⟨a,ok,fun i => ((eraseChoice_mem ..).mp (used i)).1⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,valid,_⟩ := eraseChoice_lifts_of_cover legal covers model
    exact ⟨b,valid⟩

theorem eraseChoice_exact {n : Nat} {edges : Edges n} {live : List (Tag n)}
    (legal : viable edges live) {old : Tag n} (safe : drops edges live old = true) :
    (∃ w, modelWith edges (eraseChoice live old) w) ↔ ∃ w, modelWith edges live w :=
  eraseChoice_exact_of_cover legal (drops_cover safe)

def allTags (n : Nat) : List (Tag n) :=
  (List.finRange n).flatMap fun i => choices.map (i,·)

def initial {n : Nat} (edges : Edges n) : List (Tag n) :=
  (allTags n).filter (fun t => edges t.1 t.1 t.2 t.2)

theorem allTags_mem {n : Nat} (t : Tag n) : t ∈ allTags n :=
  List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,mem_choices _,rfl⟩⟩

theorem allTags_count (n : Nat) : (allTags n).length = n*4 := by
  simp [allTags,choices,List.length_flatMap,List.map_const',List.sum_replicate]

theorem initial_viable {n : Nat} (edges : Edges n) : viable edges (initial edges) :=
  fun _ used => (List.mem_filter.mp used).2

theorem initial_exact {n : Nat} (edges : Edges n) (w : Fin n → Choice) :
    modelWith edges (initial edges) w ↔ original edges w :=
  ⟨And.left,fun all => ⟨all,fun i => List.mem_filter.mpr ⟨allTags_mem _,all i i⟩⟩⟩

def select {n : Nat} (edges : Edges n) (live : List (Tag n)) : Option (Tag n) :=
  live.find? (drops edges live)

theorem select_exact {n : Nat} {edges : Edges n} {live : List (Tag n)} {old : Tag n}
    (found : select edges live = some old) : old ∈ live ∧ drops edges live old = true :=
  ⟨List.mem_of_find?_eq_some found,List.find?_some found⟩

theorem eraseChoice_lt {n : Nat} {live : List (Tag n)} {old : Tag n} (used : old ∈ live) :
    (eraseChoice live old).length < live.length := by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨old,used,by simp⟩

def shrinkFuel {n : Nat} (edges : Edges n) : Nat → List (Tag n) → List (Tag n)
  | 0, live => live
  | k+1, live =>
      match select edges live with
      | none => live
      | some old => shrinkFuel edges k (eraseChoice live old)

theorem shrinkFuel_exact {n : Nat} (edges : Edges n) (k : Nat) (live : List (Tag n))
    (legal : viable edges live) :
    (∃ w, modelWith edges (shrinkFuel edges k live) w) ↔ ∃ w, modelWith edges live w := by
  induction k generalizing live with
  | zero => rfl
  | succ k ih =>
      cases chosen : select edges live with
      | none => simp [shrinkFuel,chosen]
      | some old =>
          rw [shrinkFuel,chosen]
          exact (ih _ (fun t ht => legal t ((eraseChoice_mem ..).mp ht).1)).trans
            (eraseChoice_exact legal (select_exact chosen).2)

theorem shrinkFuel_stops {n : Nat} (edges : Edges n) (k : Nat) (live : List (Tag n))
    (budget : live.length ≤ k) : select edges (shrinkFuel edges k live) = none := by
  induction k generalizing live with
  | zero =>
      have eq : live = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [shrinkFuel,select,eq]
  | succ k ih =>
      cases chosen : select edges live with
      | none => simp [shrinkFuel,chosen]
      | some old =>
          rw [shrinkFuel,chosen]
          have less := eraseChoice_lt (select_exact chosen).1
          exact ih _ (by omega)

def shrink {n : Nat} (edges : Edges n) : List (Tag n) :=
  let live := initial edges
  shrinkFuel edges live.length live

theorem shrink_exact {n : Nat} (edges : Edges n) :
    (∃ w, modelWith edges (shrink edges) w) ↔ ∃ w, original edges w :=
  (shrinkFuel_exact edges _ _ (initial_viable edges)).trans (exists_congr (initial_exact edges))

theorem shrink_stops {n : Nat} (edges : Edges n) : select edges (shrink edges) = none :=
  shrinkFuel_stops edges _ _ le_rfl

theorem shrink_round_bound {n : Nat} (edges : Edges n) : (initial edges).length ≤ 4*n := by
  have h : (initial edges).length ≤ (allTags n).length := List.length_filter_le _ _
  simpa [allTags_count,Nat.mul_comm] using h

private theorem otherChoices_count (a : Choice) : (otherChoices a).length = 3 := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> decide

theorem options_count {n : Nat} (live : List (Tag n)) (old : Tag n) : (options live old).length ≤ 3 := by
  have h : (options live old).length ≤ (otherChoices old.2).length := List.length_filter_le _ _
  simpa [otherChoices_count] using h

def searchNodes {n : Nat} : List (List (Tag n)) → Nat
  | [] => 1
  | row::rows => 1 + row.length * searchNodes rows

private theorem searchNodes_bound {n cap : Nat} (rows : List (List (Tag n)))
    (fits : ∀ l ∈ rows, l.length ≤ cap) : searchNodes rows ≤ (cap+1) ^ rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      have more := ih (fun l hl => fits l (by simp [hl]))
      have nonzero : 1 ≤ (cap+1)^rows.length := Nat.one_le_pow _ _ (by omega)
      rw [searchNodes,List.length_cons,pow_succ',Nat.add_mul,Nat.one_mul]
      calc
        1 + row.length * searchNodes rows ≤
            (cap+1)^rows.length + cap * (cap+1)^rows.length :=
          Nat.add_le_add nonzero (Nat.mul_le_mul (fits row (by simp)) more)
        _ = cap * (cap+1)^rows.length + (cap+1)^rows.length := Nat.add_comm ..

theorem obstruction_node_bound {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n) :
    searchNodes ((options live old).map (fun a => blockers edges (neighbors edges live old) (old.1,a))) ≤
      (live.length+1)^3 := by
  let rows := (options live old).map (fun a => blockers edges (neighbors edges live old) (old.1,a))
  have fits : ∀ l ∈ rows, l.length ≤ live.length := by
    intro l used
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp used
    have small : (blockers edges (neighbors edges live old) (old.1,a)).length ≤
        (neighbors edges live old).length := List.length_filter_le _ _
    have smallNear : (neighbors edges live old).length ≤ live.length := List.length_filter_le _ _
    exact small.trans smallNear
  have width : rows.length ≤ 3 := by simpa only [rows,List.length_map] using options_count live old
  exact (searchNodes_bound rows fits).trans (Nat.pow_le_pow_right (by omega) width)

open ThinTorso (EdgeMatrix lookup)

@[local simp] private theorem get_vector {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

def materialize {n : Nat} (edges : Edges n) (live : List (Tag n)) : EdgeMatrix n :=
  let masks := Vector.ofFn fun i => Vector.ofFn fun a : Fin 4 => live.contains (i,fromIndex a)
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun a : Fin 4 => Vector.ofFn fun b : Fin 4 =>
    (masks.get i).get a && (masks.get j).get b && edges i j (fromIndex a) (fromIndex b)

theorem materialize_exact {n : Nat} (edges : Edges n) (live : List (Tag n)) (w : Fin n → Choice) :
    original (lookup (materialize edges live)) w ↔ modelWith edges live w := by
  have normal (i j : Fin n) : lookup (materialize edges live) i j (w i) (w j) = true ↔
      (i,w i) ∈ live ∧ (j,w j) ∈ live ∧ edges i j (w i) (w j) = true := by
    simp [lookup,materialize,fromIndex_inverse,Bool.and_eq_true,and_assoc]
  constructor
  · intro yes
    exact ⟨fun i j => (normal i j).mp (yes i j) |>.2.2,fun i => (normal i i).mp (yes i i) |>.1⟩
  · rintro ⟨original,used⟩ i j
    exact (normal i j).mpr ⟨used i,used j,original i j⟩

def solvePrunedBy {n : Nat} (prune : Edges n → List (Tag n)) (edges : Edges n) : Option Bool :=
  match ThinTorso.saturate edges with
  | none => some false
  | some out =>
      if ThinTorso.remaining out = 0 then some true else
        let live := prune out
        let matrix := materialize out live
        ThinTorso.solveSaturated (lookup matrix)

theorem solvePrunedBy_exact {n : Nat} {edges : Edges n} {b : Bool}
    {prune : Edges n → List (Tag n)}
    (exactPrune : ∀ input, (∃ w, modelWith input (prune input) w) ↔ ∃ w, original input w)
    (answer : solvePrunedBy prune edges = some b) : b = true ↔ ∃ w, original edges w := by
  cases step : ThinTorso.saturate edges with
  | none =>
      have eq : false = b := by simpa [solvePrunedBy,step] using answer
      exact iff_of_false (eq ▸ Bool.false_ne_true) (ThinTorso.closeFuel_none step)
  | some out =>
      have same : (∃ w, original out w) ↔ ∃ w, original edges w := by
        constructor
        · rintro ⟨w,ww⟩
          obtain ⟨a,model,_⟩ := (ThinTorso.saturate_models step w).mp ⟨w,ww,fun _ _ => rfl⟩
          exact ⟨a,model⟩
        · rintro ⟨w,ww⟩
          obtain ⟨a,model,_⟩ := (ThinTorso.saturate_models step w).mpr ⟨w,ww,fun _ _ => rfl⟩
          exact ⟨a,model⟩
      by_cases done : ThinTorso.remaining out = 0
      · have eq : true = b := by simpa [solvePrunedBy,step,done] using answer
        have model := same.mp (ThinTorso.ready_no_wide_sat (ThinTorso.saturate_fixed step).1 done)
        exact ⟨fun _ => model,fun _ => eq.symm⟩
      · have ran : ThinTorso.solveSaturated (lookup (materialize out (prune out))) = some b := by
          simpa [solvePrunedBy,step,done] using answer
        exact (ThinTorso.solveSaturated_exact ran).trans ((exists_congr (materialize_exact out _)).trans
          ((exactPrune out).trans same))

def solvePruned {n : Nat} (edges : Edges n) : Option Bool := solvePrunedBy shrink edges

theorem solvePruned_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solvePruned edges = some b) : b = true ↔ ∃ w, original edges w :=
  solvePrunedBy_exact shrink_exact answer

def solveWithReplacement {n : Nat} (edges : Edges n) : Option Bool :=
  let reduced := Transport.quotient edges (Transport.discover edges)
  (solvePruned reduced).orElse (fun _ => ThinTorso.solveCascade edges)

theorem solveWithReplacement_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveWithReplacement edges = some b) : b = true ↔ ∃ w, original edges w := by
  let q := Transport.quotient edges (Transport.discover edges)
  cases tested : solvePruned q with
  | none => exact ThinTorso.solveCascade_exact (by simpa [solveWithReplacement,q,tested] using answer)
  | some c =>
      have eq : c = b := by simpa [solveWithReplacement,q,tested] using answer
      exact (solvePruned_exact (eq ▸ tested)).trans (Transport.quotient_exact edges)

theorem solveWithReplacement_split_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveWithReplacement edges = some b) : b = true ↔ (splitWithEdges edges).Satisfiable :=
  (solveWithReplacement_exact answer).trans (splitWithEdges_exact edges).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

