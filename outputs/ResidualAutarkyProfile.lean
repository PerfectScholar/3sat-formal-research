import ResidualUniformAutarky

/-! Exact deletion using a list of candidate polarity prescriptions. -/
namespace CanonicalResidual.AutarkyProfile

open Cslib.Logic.PL Cslib.Complexity AutarkyWidth

/-- Count clauses containing the signed literal, counting each clause once. -/
def occurrences (f : CNF Nat) (l : Literal Nat) : Nat :=
  (f.filter fun r => r.contains l).length

def prefers (f : CNF Nat) (v : Nat) : Bool :=
  decide (occurrences f (v,false) < occurrences f (v,true))

/-- The default is the more frequent sign. Try also overriding one coordinate. -/
def profile (f : CNF Nat) (override : Option Nat) (v : Nat) : Bool :=
  if override == some v then !(prefers f v) else prefers f v

def profiles (f : CNF Nat) : List (Option Nat) := none :: f.vars.map some

def pays (f : CNF Nat) (override : Option Nat) (allowed : List Nat) (r : Clause Nat) : Bool :=
  r.any fun l => allowed.contains l.1 && (profile f override l.1 == l.2)

private theorem pays_iff (f : CNF Nat) (override : Option Nat) (allowed : List Nat)
    (r : Clause Nat) : pays f override allowed r = true ↔
      ∃ l ∈ r, l.1 ∈ allowed.toFinset ∧ profile f override l.1 = l.2 := by
  simp [pays,List.any_eq_true]

def eligible (f : CNF Nat) (override : Option Nat) (allowed : List Nat) (v : Nat) : Bool :=
  f.all fun r => !CommonPivot.touches v r || pays f override allowed r

private theorem eligible_iff (f : CNF Nat) (override : Option Nat) (allowed : List Nat) (v : Nat) :
    eligible f override allowed v = true ↔ ∀ r ∈ f, (∃ l ∈ r, l.1 = v) →
      ∃ l ∈ r, l.1 ∈ allowed.toFinset ∧ profile f override l.1 = l.2 := by
  simp only [eligible,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,CommonPivot.touches_iff,pays_iff]
  classical
  exact forall_congr' fun r => imp_congr_right fun _ => by rw [or_iff_not_imp_left,not_not]

def prune (f : CNF Nat) (override : Option Nat) (allowed : List Nat) : List Nat :=
  allowed.filter (eligible f override allowed)

theorem prune_toFinset (f : CNF Nat) (override : Option Nat) (allowed : List Nat) :
    (prune f override allowed).toFinset =
      AutarkyWidth.prune f (profile f override) allowed.toFinset := by
  ext v
  simp only [prune,AutarkyWidth.prune,List.mem_toFinset,List.mem_filter,Finset.mem_filter,eligible_iff]

def greatest (f : CNF Nat) (override : Option Nat) : List Nat :=
  (prune f override)^[f.vars.length] f.vars

private theorem iterate_toFinset (f : CNF Nat) (override : Option Nat) (rounds : Nat)
    (allowed : List Nat) : ((prune f override)^[rounds] allowed).toFinset =
      pruneRounds f (profile f override) rounds allowed.toFinset := by
  induction rounds generalizing allowed with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,prune_toFinset]
    rfl

theorem greatest_sound (f : CNF Nat) (override : Option Nat) :
    Autarky f (greatest f override).toFinset (profile f override) := by
  unfold greatest
  rw [iterate_toFinset]
  exact rounds_enough _ _ _ _ (List.toFinset_card_le f.vars)

theorem greatest_contains {f : CNF Nat} {override : Option Nat} {a : Finset Nat}
    (safe : Autarky f a (profile f override)) (subset : a ⊆ f.vars.toFinset) :
    a ⊆ (greatest f override).toFinset := by
  unfold greatest
  rw [iterate_toFinset]
  exact rounds_preserve safe subset _

theorem greatest_within (f : CNF Nat) (override : Option Nat) :
    (greatest f override).toFinset ⊆ f.vars.toFinset := by
  unfold greatest
  rw [iterate_toFinset]
  exact rounds_subset _ _ _ _

def domains (f : CNF Nat) : List Nat := (profiles f).flatMap (greatest f)

/-- Overlapping domains may use conflicting values. Their erasures can still be composed. -/
def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (domains f) f

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := UniformAutarky.erase_sublist _ _

theorem erase_append (a b : List Nat) (f : CNF Nat) :
    UniformAutarky.erase (a ++ b) f = UniformAutarky.erase b (UniformAutarky.erase a f) := by
  simp only [UniformAutarky.erase,List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    UniformAutarky.touches_iff,List.mem_toFinset,List.mem_append]
  constructor
  · intro h
    exact ⟨fun ⟨l,hl,hb⟩ => h ⟨l,hl,Or.inr hb⟩, fun ⟨l,hl,ha⟩ => h ⟨l,hl,Or.inl ha⟩⟩
  · rintro ⟨hb,ha⟩ ⟨l,hl,mem⟩
    exact mem.elim (fun h => ha ⟨l,hl,h⟩) (fun h => hb ⟨l,hl,h⟩)

private theorem erase_profiles_sat (f g : CNF Nat) (sub : g ⊆ f)
    (choices : List (Option Nat)) :
    (UniformAutarky.erase (choices.flatMap (greatest f)) g).Satisfiable ↔ g.Satisfiable := by
  induction choices generalizing g with
  | nil =>
    change (UniformAutarky.erase [] g).Satisfiable ↔ g.Satisfiable
    have same : UniformAutarky.erase [] g = g := by
      apply List.filter_eq_self.mpr
      intro r _
      simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
        List.toFinset_nil,Finset.notMem_empty, and_false,exists_false,not_false_eq_true]
    rw [same]
  | cons o rest ih =>
    rw [List.flatMap_cons,erase_append]
    have sub' : UniformAutarky.erase (greatest f o) g ⊆ f :=
      fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1
    exact (ih _ sub').trans (UniformAutarky.erase_prescribed_sat
      (fun r hr => greatest_sound f o r (sub hr)))

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  erase_profiles_sat f f (fun _ h => h) (profiles f)

theorem domains_contains {f : CNF Nat} {o : Option Nat} (offered : o ∈ profiles f)
    {a : Finset Nat} {value : Nat → Bool} (safe : Autarky f a value)
    (inside : a ⊆ f.vars.toFinset) (agree : ∀ v ∈ a, profile f o v = value v) :
    a ⊆ (domains f).toFinset := by
  have safe' : Autarky f a (profile f o) := by
    intro r hr hit
    obtain ⟨l,hl,marked,good⟩ := safe r hr hit
    exact ⟨l,hl,marked,(agree l.1 marked).trans good⟩
  intro v hv
  exact List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨o,offered,List.mem_toFinset.mp (greatest_contains safe' inside hv)⟩)

def round (f : CNF Nat) : CNF Nat := UniformAutarky.prepare (step f)

theorem round_sublist (f : CNF Nat) : (round f).Sublist f :=
  (UniformAutarky.prepare_sublist _).trans (step_sublist f)

theorem round_sat (f : CNF Nat) : (round f).Satisfiable ↔ f.Satisfiable :=
  (UniformAutarky.prepare_sat _).trans (step_sat f)

def prepare (f : CNF Nat) : CNF Nat := round^[f.length+1] f

private theorem iterate_sublist (n : Nat) (f : CNF Nat) : (round^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact (round_sublist _).trans ih

theorem prepare_sublist (f : CNF Nat) : (prepare f).Sublist f := iterate_sublist _ _

theorem prepare_round_sublist (f : CNF Nat) : (prepare f).Sublist (round f) := by
  unfold prepare
  rw [Function.iterate_succ_apply]
  exact iterate_sublist _ _

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have same (n : Nat) : (round^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply',round_sat,ih]
  exact same _

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.length < n) :
    round (round^[n] f) = round^[n] f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases done : round f = f
    · have fixed (i : Nat) : round^[i] f = f := by
        induction i with
        | zero => rfl
        | succ _ hi => rw [Function.iterate_succ_apply',hi,done]
      rwa [fixed]
    · have shorter := lt_of_le_of_ne (round_sublist f).length_le
        (fun eq => done ((round_sublist f).eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) : round (prepare f) = prepare f :=
  fixed_after _ _ (Nat.lt_succ_self _)

def decideWithProfiles (k cap : Nat) (f : CNF Nat) : Bool :=
  if BinaryLookahead.widthTest f then BinaryLookahead.decideWithLookahead k cap (prepare f) else false

theorem decideWithProfiles_correct (k cap : Nat) (f : CNF Nat) :
    decideWithProfiles k cap f = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  cases h : BinaryLookahead.widthTest f
  · have no : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← width,h]; decide
    simp [decideWithProfiles,h,ThreeSAT,no]
  · have initial := width.mp h
    have rest : ∀ r ∈ prepare f, r.length ≤ 3 := fun r hr => initial r ((prepare_sublist f).subset hr)
    simp only [decideWithProfiles,h,ite_true,BinaryLookahead.decideWithLookahead_correct]
    exact (and_iff_right rest).trans ((prepare_sat f).trans (and_iff_right initial).symm)

end CanonicalResidual.AutarkyProfile

#print axioms CanonicalResidual.AutarkyProfile.step_sat
#print axioms CanonicalResidual.AutarkyProfile.domains_contains
#print axioms CanonicalResidual.AutarkyProfile.prepare_fixed
#print axioms CanonicalResidual.AutarkyProfile.decideWithProfiles_correct
