import ResidualFourChoiceReplacementSolve

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
namespace JointRefutation

def condition {n : Nat} (edges : Edges n) (live pins : List (Tag n)) : List (Tag n) :=
  live.filter fun t => pins.all (agrees edges t)

theorem condition_exact {n : Nat} (edges : Edges n) (live pins : List (Tag n))
    (w : Fin n → Choice) :
    modelWith edges (condition edges live pins) w ↔
      modelWith edges live w ∧ ∀ t ∈ pins, w t.1 = t.2 := by
  constructor
  · intro model
    refine ⟨⟨model.1,fun i => (List.mem_filter.mp (model.2 i)).1⟩,?_⟩
    intro t used
    have same := List.all_eq_true.mp (List.mem_filter.mp (model.2 t.1)).2 t used
    simpa [agrees] using same
  · rintro ⟨model,fixed⟩
    refine ⟨model.1,fun i => List.mem_filter.mpr ⟨model.2 i,List.all_eq_true.mpr ?_⟩⟩
    intro t used
    have eq : (t.1,w t.1) = t := Prod.ext rfl (fixed t used)
    rw [← eq]
    exact model_agrees model.1 i t.1

abbrev Cache (n : Nat) := List (List (Tag n))

def CacheSound {n : Nat} (edges : Edges n) (cache : Cache n) : Prop :=
  ∀ key ∈ cache, ¬ ∃ w, modelWith edges key w

def hit {n : Nat} (cache : Cache n) (key : List (Tag n)) : Bool :=
  cache.any fun stored => key.all stored.contains

theorem hit_exact {n : Nat} (cache : Cache n) (key : List (Tag n)) :
    hit cache key = true ↔ ∃ stored ∈ cache, key ⊆ stored := by
  simp only [hit,List.any_eq_true,List.all_eq_true,List.contains_iff_mem,List.subset_def]

theorem hit_sound {n : Nat} {edges : Edges n} {cache : Cache n} {key : List (Tag n)}
    (sound : CacheSound edges cache) (found : hit cache key = true) :
    ¬ ∃ w, modelWith edges key w := by
  obtain ⟨stored,mem,sub⟩ := (hit_exact ..).mp found
  rintro ⟨w,model⟩
  exact sound stored mem ⟨w,model.1,fun i => sub (model.2 i)⟩

def refute {n : Nat} (edges : Edges n) (key : List (Tag n)) (cache : Cache n) :
    Bool × Cache n :=
  if hit cache key then (true,cache)
  else match ThinTorso.solveSaturated (ThinTorso.lookup (materialize edges key)) with
    | some false => (true,key::cache)
    | _ => (false,cache)

theorem refute_reuses {n : Nat} {edges : Edges n} {cache : Cache n} {key stored : List (Tag n)}
    (mem : stored ∈ cache) (sub : key ⊆ stored) : refute edges key cache = (true,cache) := by
  simp [refute,(hit_exact ..).mpr ⟨stored,mem,sub⟩]

theorem refute_sound {n : Nat} (edges : Edges n) (key : List (Tag n)) (cache : Cache n)
    (sound : CacheSound edges cache) :
    CacheSound edges (refute edges key cache).2 ∧
      ((refute edges key cache).1 = true → ¬ ∃ w, modelWith edges key w) := by
  cases found : hit cache key with
  | true => simpa [refute,found] using And.intro sound (hit_sound sound found)
  | false =>
      cases ran : ThinTorso.solveSaturated (ThinTorso.lookup (materialize edges key)) with
      | none => simp [refute,found,ran,sound]
      | some b =>
          cases b
          · have impossible : ¬ ∃ w, modelWith edges key w := by
              rintro ⟨w,model⟩
              exact Bool.false_ne_true ((ThinTorso.solveSaturated_exact ran).mpr
                ⟨w,(materialize_exact ..).mpr model⟩)
            have next : CacheSound edges (key::cache) := by
              intro stored mem
              rcases List.mem_cons.mp mem with same | earlier
              · simpa [same] using impossible
              · exact sound stored earlier
            simpa [refute,found,ran] using And.intro next impossible
          · simp [refute,found,ran,sound]

def firstWith {A S : Type} (test : A → S → Bool × S) : List A → S → Option A × S
  | [], state => (none,state)
  | a::rest, state =>
      let result := test a state
      if result.1 then (some a,result.2) else firstWith test rest result.2

theorem firstWith_spec {A S : Type} (test : A → S → Bool × S)
    (Inv : S → Prop) (Accept Witness : A → Prop)
    (step : ∀ a s, Inv s → Inv (test a s).2 ∧
      ((test a s).1 = true → Accept a) ∧ (Witness a → (test a s).1 = true))
    (xs : List A) (s : S) (sound : Inv s) :
    Inv (firstWith test xs s).2 ∧
      (∀ a, (firstWith test xs s).1 = some a → a ∈ xs ∧ Accept a) ∧
      ((∃ a ∈ xs, Witness a) → (firstWith test xs s).1.isSome = true) := by
  induction xs generalizing s with
  | nil => simp [firstWith,sound]
  | cons a rest ih =>
      obtain ⟨next,accept,find⟩ := step a s sound
      cases found : (test a s).1 with
      | false =>
          obtain ⟨inv,correct,complete⟩ := ih (test a s).2 next
          simp only [firstWith,found,Bool.false_eq_true,↓reduceIte]
          refine ⟨inv,fun b hb => ?_,?_⟩
          · obtain ⟨used,valid⟩ := correct b hb
            exact ⟨List.mem_cons_of_mem _ used,valid⟩
          · rintro ⟨b,mem,good⟩
            rcases List.mem_cons.mp mem with same | earlier
            · subst b
              exact False.elim (Bool.false_ne_true (found.symm.trans (find good)))
            · exact complete ⟨b,earlier,good⟩
      | true =>
          simp only [firstWith,found,↓reduceIte,Option.some.injEq,Option.isSome_some]
          exact ⟨next,fun b same => same ▸ ⟨List.mem_cons_self,accept found⟩,fun _ => trivial⟩

def joint {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n)
    (near : List (Tag n)) : List (List (Tag n)) → List (Tag n) → Cache n → Bool × Cache n
  | [], picked, cache =>
      if support edges near picked then
        let result := refute edges (condition edges live (old::picked)) cache
        (!result.1,result.2)
      else (false,cache)
  | row::rows, picked, cache =>
      let result := firstWith (fun t state =>
        if picked.all (agrees edges t) then joint edges live old near rows (t::picked) state
        else (false,state)) row cache
      (result.1.isSome,result.2)

theorem model_neighbor {n : Nat} {edges : Edges n} {live : List (Tag n)} {old : Tag n}
    {w : Fin n → Choice} (model : modelWith edges live w) (fixed : w old.1 = old.2)
    (i : Fin n) : (i,w i) ∈ neighbors edges live old := by
  have oldEq : (old.1,w old.1) = old := Prod.ext rfl fixed
  have fit := model_agrees model.1 old.1 i
  rw [oldEq] at fit
  exact List.mem_filter.mpr ⟨model.2 i,fit⟩

theorem joint_sound {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n)
    (rows : List (List (Tag n))) (picked : List (Tag n)) (cache : Cache n)
    (sound : CacheSound edges cache) :
    CacheSound edges (joint edges live old (neighbors edges live old) rows picked cache).2 ∧
      (∀ w, modelWith edges live w → w old.1 = old.2 →
        (∀ t ∈ picked, w t.1 = t.2) →
        (∀ rs ∈ rows, ∃ t ∈ rs, w t.1 = t.2) →
        (joint edges live old (neighbors edges live old) rows picked cache).1 = true) := by
  induction rows generalizing picked cache with
  | nil =>
      let key := condition edges live (old::picked)
      obtain ⟨next,valid⟩ := refute_sound edges key cache sound
      refine ⟨?_,?_⟩
      · by_cases ready : support edges (neighbors edges live old) picked = true
        · simpa [joint,ready,key] using next
        · simpa [joint,ready] using sound
      · intro w model fixed all _
        have ready : support edges (neighbors edges live old) picked = true := by
          apply (support_exact ..).mpr
          intro i
          refine ⟨(i,w i),model_neighbor model fixed i,rfl,fun t used => ?_⟩
          have eq : (t.1,w t.1) = t := Prod.ext rfl (all t used)
          rw [← eq]
          exact model_agrees model.1 i t.1
        have present : modelWith edges key w := (condition_exact ..).mpr
          ⟨model,fun t used => (List.mem_cons.mp used).elim (fun eq => eq.symm ▸ fixed) (all t)⟩
        have no := Bool.eq_false_of_not_eq_true (fun yes => valid yes ⟨w,present⟩)
        simp [joint,ready,show (refute edges (condition edges live (old::picked)) cache).1 = false from no]
  | cons row rows ih =>
      let near := neighbors edges live old
      let test (t : Tag n) (state : Cache n) :=
        if picked.all (agrees edges t) then joint edges live old near rows (t::picked) state
        else (false,state)
      have invariant (t : Tag n) (state : Cache n) (valid : CacheSound edges state) :
          CacheSound edges (test t state).2 := by
        by_cases consistent : picked.all (agrees edges t) = true
        · simpa [test,consistent,near] using (ih (t::picked) state valid).1
        · simpa [test,consistent] using valid
      refine ⟨?_,?_⟩
      · exact (firstWith_spec test (CacheSound edges) (fun _ => True) (fun _ => False)
          (fun t s ok => ⟨invariant t s ok,fun _ => trivial,False.elim⟩) row cache sound).1
      · intro w model fixed all witnesses
        have accepts (t : Tag n) (state : Cache n) (valid : CacheSound edges state)
            (selected : w t.1 = t.2) : (test t state).1 = true := by
          have ok : picked.all (agrees edges t) = true := List.all_eq_true.mpr fun u used => by
            have eqT : (t.1,w t.1) = t := Prod.ext rfl selected
            have eqU : (u.1,w u.1) = u := Prod.ext rfl (all u used)
            rw [← eqT,← eqU]
            exact model_agrees model.1 t.1 u.1
          have found := (ih (t::picked) state valid).2 w model fixed
            (fun u used => (List.mem_cons.mp used).elim (fun eq => eq.symm ▸ selected) (all u))
            (fun rs used => witnesses rs (List.mem_cons_of_mem _ used))
          simpa [test,ok,near] using found
        exact (firstWith_spec test (CacheSound edges) (fun _ => True) (fun t => w t.1 = t.2)
          (fun t s ok => ⟨invariant t s ok,fun _ => trivial,accepts t s ok⟩)
          row cache sound).2.2 (witnesses row List.mem_cons_self)

def certify {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n)
    (cache : Cache n) : Bool × Cache n :=
  let near := neighbors edges live old
  let rows := (options live old).map fun a => blockers edges near (old.1,a)
  let result := joint edges live old near rows [] cache
  (!result.1,result.2)

theorem certify_sound {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n)
    (cache : Cache n) (sound : CacheSound edges cache) :
    CacheSound edges (certify edges live old cache).2 ∧
      ((certify edges live old cache).1 = true → CoversModels edges live old) := by
  classical
  let near := neighbors edges live old
  let rows := (options live old).map fun a => blockers edges near (old.1,a)
  obtain ⟨next,finds⟩ := joint_sound edges live old rows [] cache sound
  refine ⟨next,?_⟩
  intro safe w model fixed
  by_contra failed
  have witnesses (rs : List (Tag n)) (belongs : rs ∈ rows) : ∃ t ∈ rs, w t.1 = t.2 := by
    obtain ⟨a,used,rfl⟩ := List.mem_map.mp belongs
    have cannot : ¬ ∀ i ≠ old.1, agrees edges (old.1,a) (i,w i) = true :=
      fun works => failed ⟨a,used,works⟩
    push Not at cannot
    obtain ⟨i,away,bad⟩ := cannot
    exact ⟨(i,w i),(blockers_exact ..).mpr
      ⟨model_neighbor model fixed i,away,Bool.eq_false_of_not_eq_true bad⟩,rfl⟩
  have found := finds w model fixed (by simp) witnesses
  change (!(joint edges live old (neighbors edges live old) rows [] cache).1) = true at safe
  rw [found] at safe
  contradiction

end JointRefutation
end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
