import ResidualPhaseChoiceHellyLocalNative

/-! Keep one exact ternary factor across a degree-three row elimination. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.Ternary

open Cslib.Logic.PL
open ChoicePair (Domain Choice State Relation Model Unique others neighbors offer allowed)

abbrev Boundary := Domain × Domain × Domain
abbrev Entry := Choice × Choice × Choice

def near (s : State) (r : Domain) : List Domain := neighbors s.2 r (others s.1 r)

def entries (p : Boundary) : List Entry :=
  p.1.1.flatMap fun a => p.2.1.1.flatMap fun b =>
    p.2.2.1.map fun c => (offer p.1 a,offer p.2.1 b,offer p.2.2 c)

def table (s : State) (r : Domain) (p : Boundary) : List Entry :=
  (entries p).filter (fun t => ChoiceHelly.commonThree s.2 r t.1 t.2.1 t.2.2)

theorem entries_iff {p : Boundary} {t : Entry} :
    t ∈ entries p ↔ ∃ a ∈ p.1.1, ∃ b ∈ p.2.1.1, ∃ c ∈ p.2.2.1,
      (offer p.1 a,offer p.2.1 b,offer p.2.2 c) = t := by
  simp only [entries,List.mem_flatMap,List.mem_map]

theorem entries_count (p : Boundary) : (entries p).length = p.1.1.length * p.2.1.1.length * p.2.2.1.length := by
  have constant {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
      (size : ∀ a ∈ xs,(f a).length = n) : (xs.flatMap f).length = xs.length * n := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,size a List.mem_cons_self,
        ih (fun b hb => size b (List.mem_cons_of_mem _ hb)),Nat.succ_mul,Nat.add_comm]
  unfold entries
  rw [constant _ _ (p.2.1.1.length * p.2.2.1.length) (fun _ _ =>
    constant _ _ _ (fun _ _ => List.length_map ..)),Nat.mul_assoc]

theorem table_bound (s : State) (r : Domain) (p : Boundary)
    (a : p.1.1.length ≤ 3) (b : p.2.1.1.length ≤ 3) (c : p.2.2.1.length ≤ 3) :
    (table s r p).length ≤ 27 := by
  exact (List.length_filter_le ..).trans ((entries_count p).le.trans ((Nat.mul_le_mul (Nat.mul_le_mul a b) c).trans (by decide)))

def agrees (x y : Choice) : Bool := x.1 != y.1 || x.2 == y.2

def locks (t : Entry) (x : Choice) : Bool := agrees x t.1 && agrees x t.2.1 && agrees x t.2.2

def lockRow (t : Entry) (d : Domain) : Domain :=
  (d.1.filter (fun l => locks t (offer d l)),d.2)

def lock (s : State) (r : Domain) (t : Entry) : State :=
  ((others s.1 r).map (lockRow t),s.2)

private theorem agrees_iff {x y : Choice} : agrees x y = true ↔ x.1 = y.1 → x.2 = y.2 := by
  simp only [agrees,Bool.or_eq_true_iff,bne_iff_ne,beq_iff_eq]
  tauto

theorem locks_iff {t : Entry} {x : Choice} :
    locks t x = true ↔
      (x.1 = t.1.1 → x.2 = t.1.2) ∧ (x.1 = t.2.1.1 → x.2 = t.2.1.2) ∧
        (x.1 = t.2.2.1 → x.2 = t.2.2.2) := by
  simp only [locks,Bool.and_eq_true_iff,agrees_iff,and_assoc]

theorem lock_unique {s : State} {r : Domain} {t : Entry} (unique : Unique s) : Unique (lock s r t) := by
  change (((others s.1 r).map (lockRow t)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

private theorem mem_rest {s : State} {r d : Domain} :
    d ∈ others s.1 r ↔ d ∈ s.1 ∧ d.2 ≠ r.2 := by simp [others,List.mem_filter]

private theorem mem_near {s : State} {r d : Domain} :
    d ∈ near s r ↔ d ∈ others s.1 r ∧ ChoicePair.touches s.2 r d = true :=
  List.mem_filter

private theorem unconstrained {s : State} {r d : Domain} (no : ChoicePair.touches s.2 r d ≠ true)
    {a b : Literal Nat} (ha : a ∈ r.1) (hb : b ∈ d.1) :
    allowed s.2 (offer r a) (offer d b) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro fail
  exact no (List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,by simp [fail]⟩⟩)

theorem table_elimination_exact {s : State} {r : Domain} {p : Boundary}
    (unique : Unique s) (used : r ∈ s.1) (border : near s r = [p.1,p.2.1,p.2.2]) :
    Model s ↔ ∃ t ∈ table s r p, Model (lock s r t) := by
  have aIn : p.1 ∈ others s.1 r := (mem_near.mp (by rw [border]; simp)).1
  have bIn : p.2.1 ∈ others s.1 r := (mem_near.mp (by rw [border]; simp)).1
  have cIn : p.2.2 ∈ others s.1 r := (mem_near.mp (by rw [border]; simp)).1
  constructor
  · rintro ⟨w,values,pairs⟩
    let t : Entry := (offer p.1 (w p.1.2),offer p.2.1 (w p.2.1.2),offer p.2.2 (w p.2.2.2))
    have tuple : t ∈ entries p := entries_iff.mpr ⟨_,
      values _ (mem_rest.mp aIn).1,_,values _ (mem_rest.mp bIn).1,_,values _ (mem_rest.mp cIn).1,rfl⟩
    have support (d : Domain) (hd : d ∈ others s.1 r) :=
      pairs r used d (mem_rest.mp hd).1 (Ne.symm (mem_rest.mp hd).2)
    have yes : t ∈ table s r p := List.mem_filter.mpr ⟨tuple,List.any_eq_true.mpr
      ⟨w r.2,values r used,by simp [t,support _ aIn,support _ bIn,support _ cIn]⟩⟩
    refine ⟨t,yes,w,?_,?_⟩
    · intro d hd
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
      refine List.mem_filter.mpr ⟨values q (mem_rest.mp hq).1,locks_iff.mpr ?_⟩
      exact ⟨congrArg w,congrArg w,congrArg w⟩
    · intro a ha b hb ne
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
      exact pairs q (mem_rest.mp hq).1 u (mem_rest.mp hu).1 ne
  · rintro ⟨t,ht,w,values,pairs⟩
    obtain ⟨listed,common⟩ := List.mem_filter.mp ht
    obtain ⟨z,hz,agreesAll⟩ := List.any_eq_true.mp common
    have halves := Bool.and_eq_true_iff.mp agreesAll
    have firstTwo := Bool.and_eq_true_iff.mp halves.1
    have saved (d : Domain) (hd : d ∈ others s.1 r) : lockRow t d ∈ (lock s r t).1 :=
      List.mem_map_of_mem hd
    have row (d : Domain) (hd : d ∈ others s.1 r) : w d.2 ∈ d.1 ∧ locks t (offer d (w d.2)) = true :=
      List.mem_filter.mp (values _ (saved d hd))
    obtain ⟨a,_,b,_,c,_,rfl⟩ := entries_iff.mp listed
    have atA := (locks_iff.mp (row _ aIn).2).1 rfl
    have atB := (locks_iff.mp (row _ bIn).2).2.1 rfl
    have atC := (locks_iff.mp (row _ cIn).2).2.2 rfl
    change w p.1.2 = a at atA
    change w p.2.1.2 = b at atB
    change w p.2.2.2 = c at atC
    have joins (d : Domain) (hd : d ∈ others s.1 r) : allowed s.2 (offer r z) (offer d (w d.2)) = true := by
      by_cases touches : ChoicePair.touches s.2 r d = true
      · have whereAt : d ∈ near s r := mem_near.mpr ⟨hd,touches⟩
        rw [border] at whereAt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at whereAt
        rcases whereAt with rfl | rfl | rfl
        · rw [atA]
          exact firstTwo.1
        · rw [atB]
          exact firstTwo.2
        · rw [atC]
          exact halves.2
      · exact unconstrained touches hz (row d hd).1
    let model := Function.update w r.2 z
    have atR : model r.2 = z := by simp [model]
    have stays (d : Domain) (different : d.2 ≠ r.2) : model d.2 = w d.2 :=
      Function.update_of_ne different _ _
    refine ⟨model,?_,?_⟩
    · intro d hd
      by_cases same : d.2 = r.2
      · have eq := ChoicePair.eq_of_id unique hd used same
        subst d
        rwa [atR]
      · rw [stays _ same]
        exact (row _ (mem_rest.mpr ⟨hd,same⟩)).1
    · intro d hd e he diff
      by_cases atD : d.2 = r.2
      · have eq := ChoicePair.eq_of_id unique hd used atD
        subst d
        rw [atR,stays _ diff.symm]
        exact joins e (mem_rest.mpr ⟨he,diff.symm⟩)
      · by_cases atE : e.2 = r.2
        · have eq := ChoicePair.eq_of_id unique he used atE
          subst e
          rw [stays _ diff,atR,ChoicePair.allowed_symm]
          exact joins d (mem_rest.mpr ⟨hd,diff⟩)
        · rw [stays _ atD,stays _ atE]
          exact pairs (lockRow _ d) (saved _ (mem_rest.mpr ⟨hd,atD⟩))
            (lockRow _ e) (saved _ (mem_rest.mpr ⟨he,atE⟩)) diff

def finishEntry (s : State) (r : Domain) (t : Entry) : Option Bool :=
  ChoicePair.decideResidual (ChoicePair.sweep (lock s r t))

theorem finishEntry_exact {s : State} (unique : Unique s) {r : Domain} {t : Entry} {b : Bool}
    (out : finishEntry s r t = some b) : b = true ↔ ¬ Model (lock s r t) :=
  (ChoicePair.residual_exact out).trans (not_congr (ChoicePair.sweep_exact (lock_unique unique)))

def outcomes (s : State) (r : Domain) (p : Boundary) : List (Option Bool) :=
  (table s r p).map (finishEntry s r)

def decideTable (s : State) (r : Domain) (p : Boundary) : Option Bool :=
  let results := outcomes s r p
  if results.contains (some false) then some false
  else if results.all (· == some true) then some true else none

theorem decideTable_exact {s : State} {r : Domain} {p : Boundary} {b : Bool}
    (unique : Unique s) (used : r ∈ s.1) (border : near s r = [p.1,p.2.1,p.2.2])
    (out : decideTable s r p = some b) : b = true ↔ ¬ Model s := by
  have equiv := table_elimination_exact unique used border
  unfold decideTable at out
  dsimp only at out
  split at out
  · rename_i reported
    have bit : false = b := Option.some.inj out
    subst b
    obtain ⟨t,ht,found⟩ := List.mem_map.mp (List.contains_iff_mem.mp reported)
    have model : Model s := equiv.mpr ⟨t,ht,by
      by_contra impossible
      exact Bool.false_ne_true ((finishEntry_exact unique found).mpr impossible)⟩
    simp [model]
  · split at out
    · rename_i refuted
      have bit : true = b := Option.some.inj out
      subst b
      have impossible : ¬ Model s := by
        intro model
        obtain ⟨t,ht,keep⟩ := equiv.mp model
        have found := beq_iff_eq.mp (List.all_eq_true.mp refuted _ (List.mem_map_of_mem ht))
        exact ((finishEntry_exact unique found).mp rfl) keep
      simp [impossible]
    · contradiction

def atDegreeThree (s : State) (r : Domain) : Bool := (near s r).length == 3

def pick (s : State) : Option Domain := s.1.find? (atDegreeThree s)

def tryTable (s : State) (r : Domain) : Option Bool :=
  match near s r with
  | [a,b,c] => decideTable s r (a,b,c)
  | _ => none

def resume (s : State) : Option Bool :=
  (pick s).elim none (tryTable s)

theorem resume_exact {s : State} (unique : Unique s) {b : Bool} (out : resume s = some b) :
    b = true ↔ ¬ Model s := by
  cases found : pick s with
  | none => simp [resume,found] at out
  | some r =>
    have used := List.mem_of_find?_eq_some found
    have result : tryTable s r = some b := by simpa [resume,found] using out
    unfold tryTable at result
    split at result
    · rename_i a c d shape
      exact decideTable_exact unique used shape result
    · contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.Ternary
