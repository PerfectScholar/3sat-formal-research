import ResidualPhaseRelativeBorderPortChainTables

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Support

open Cslib.Logic.PL Cslib.Logic.PL.CSP

abbrev Mask := List Bool

def retain {A : Type} (m : Mask) (xs : List A) : List A :=
  ((m.zip xs).filter Prod.fst).map Prod.snd

private theorem retain_nil {A : Type} (m : Mask) : retain m ([] : List A)=[] := by
  cases m <;> rfl

private theorem retain_cons {A : Type} (b : Bool) (m : Mask) (x : A) (xs : List A) :
    retain (b::m) (x::xs)=(if b then x::retain m xs else retain m xs) := by
  cases b <;> rfl

theorem retain_sublist {A : Type} (m : Mask) (xs : List A) : List.Sublist (retain m xs) xs := by
  induction m generalizing xs with
  | nil => exact List.nil_sublist _
  | cons b tail ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases b
      · exact (ih xs).cons x
      · exact (ih xs).cons_cons x

theorem length_retain {A : Type} (m : Mask) (xs : List A) (same : m.length=xs.length) :
    (retain m xs).length=m.count true := by
  induction m generalizing xs with
  | nil => rfl
  | cons b tail ih =>
    cases xs with
    | nil => simp at same
    | cons x xs =>
      have len : tail.length=xs.length := Nat.succ.inj same
      cases b <;> simp [retain_cons,ih xs len]

theorem retain_map {A B : Type} (m : Mask) (xs : List A) (g : A → B) :
    retain m (xs.map g)=(retain m xs).map g := by
  induction m generalizing xs with
  | nil => rfl
  | cons b tail ih =>
    cases xs with
    | nil => simp [retain_nil]
    | cons x xs => cases b <;> simp [retain_cons,ih]

theorem retain_full {A : Type} (xs : List A) :
    retain (List.replicate xs.length true) xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,retain_cons,ih]

def agrees (m : Mask) (r : Table) (x y : List Bool) : Bool :=
  (retain m x != retain m y) || (r.sem x == r.sem y)

def test (c : Constraint Table Nat) (m : Mask) : Bool :=
  let worlds := choices c.scope.length
  worlds.all fun x => worlds.all (agrees m c.rel x)

theorem test_iff (c : Constraint Table Nat) (m : Mask) :
    test c m=true ↔ ∀ x∈choices c.scope.length, ∀ y∈choices c.scope.length,
      retain m x=retain m y → c.rel.sem x=c.rel.sem y := by
  simp only [test,List.all_eq_true,agrees,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h x hx y hy same
    exact (h x hx y hy).resolve_left (not_not_intro same)
  · intro h x hx y hy
    by_cases same : retain m x=retain m y
    · exact Or.inr (h x hx y hy same)
    · exact Or.inl same

theorem full_test {c : Constraint Table Nat} (width : c.scope.length≤3) :
    test c (List.replicate c.scope.length true)=true := by
  apply (test_iff _ _).mpr
  intro x hx y hy same
  have a := (choices_exact width x).mp hx
  have b := (choices_exact width y).mp hy
  rw [← a,retain_full] at same
  rw [a,← b,retain_full] at same
  rw [same]

def masksOfWidth (c : Constraint Table Nat) (k : Nat) : Option Mask :=
  (choices c.scope.length).find? fun m => (m.count true == k) && test c m

theorem returned_mask {c : Constraint Table Nat} {k : Nat} {m : Mask}
    (h : masksOfWidth c k=some m) :
    m∈choices c.scope.length ∧ m.count true=k ∧ test c m=true := by
  have member := List.mem_of_find?_eq_some h
  have works := List.find?_some h
  simp only [Bool.and_eq_true,beq_iff_eq] at works
  exact ⟨member,works⟩

theorem missing_mask {c : Constraint Table Nat} {k : Nat} (h : masksOfWidth c k=none)
    {m : Mask} (member : m∈choices c.scope.length) (arity : m.count true=k) :
    test c m=false := by
  have rejected := List.find?_eq_none.mp h m member
  simpa [arity] using rejected

def choose (c : Constraint Table Nat) : Mask :=
  match masksOfWidth c 0 with
  | some m => m
  | none => match masksOfWidth c 1 with
    | some m => m
    | none => match masksOfWidth c 2 with
      | some m => m
      | none => List.replicate c.scope.length true

theorem choose_valid {c : Constraint Table Nat} (width : c.scope.length≤3) :
    (choose c).length=c.scope.length ∧ test c (choose c)=true := by
  unfold choose
  split
  · rename_i h
    exact ⟨(choices_exact width _).mp (returned_mask h).1,(returned_mask h).2.2⟩
  · split
    · rename_i h
      exact ⟨(choices_exact width _).mp (returned_mask h).1,(returned_mask h).2.2⟩
    · split
      · rename_i h
        exact ⟨(choices_exact width _).mp (returned_mask h).1,(returned_mask h).2.2⟩
      · exact ⟨List.length_replicate,full_test width⟩

theorem choose_minimal {c : Constraint Table Nat} (width : c.scope.length≤3)
    {m : Mask} (len : m.length=c.scope.length) (valid : test c m=true) :
    (choose c).count true≤m.count true := by
  have listed := (choices_exact width m).mpr len
  have excluded (k : Nat) (none : masksOfWidth c k=Option.none) : m.count true≠k := by
    intro eq
    have impossible := missing_mask none listed eq
    rw [valid] at impossible
    contradiction
  have size := (List.count_le_length (a := true) (l := m)).trans (len.le.trans width)
  unfold choose
  split
  · rename_i found
    rw [(returned_mask found).2.1]
    exact Nat.zero_le _
  · rename_i no0
    have above0 := excluded 0 no0
    split
    · rename_i found
      rw [(returned_mask found).2.1]
      omega
    · rename_i no1
      have above1 := excluded 1 no1
      split
      · rename_i found
        rw [(returned_mask found).2.1]
        omega
      · rename_i no2
        have above2 := excluded 2 no2
        simp only [List.count_replicate_self]
        omega

def entries (c : Constraint Table Nat) (m : Mask) : List (List Bool) :=
  ((choices c.scope.length).filter c.rel.sem).map (retain m)

def projectConstraint (c : Constraint Table Nat) (m : Mask) : Constraint Table Nat :=
  ⟨⟨(retain m c.scope).length,entries c m⟩,retain m c.scope⟩

def reduce (c : Constraint Table Nat) : Constraint Table Nat := projectConstraint c (choose c)

theorem reduce_scope (c : Constraint Table Nat) :
    List.Sublist (reduce c).scope c.scope := retain_sublist _ _

theorem reduce_rows (c : Constraint Table Nat) : (reduce c).rel.rows.length≤8 :=
  (List.length_map _).le.trans ((List.length_filter_le _ _).trans (choices_count _))

theorem reduce_formed {c : Constraint Table Nat} (width : c.scope.length≤3) :
    (reduce c).rel.wellFormed=true := by
  apply Table.wellFormed_eq_true.mpr
  intro row present
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp present
  have maskLen := (choose_valid width).1
  have rowLen := (choices_exact width w).mp (List.mem_filter.mp hw).1
  change (retain (choose c) w).length=(retain (choose c) c.scope).length
  rw [length_retain _ _ (maskLen.trans rowLen.symm),length_retain _ _ maskLen]

theorem reduce_point {c : Constraint Table Nat} (width : c.scope.length≤3) (a : Nat → Bool) :
    (reduce c).eval Table.sem a=true ↔ c.eval Table.sem a=true := by
  let w := c.scope.map a
  have live : w∈choices c.scope.length := (choices_exact width w).mpr (List.length_map _)
  change (reduce c).rel.sem ((retain (choose c) c.scope).map a)=true ↔ c.rel.sem w=true
  rw [← retain_map,Table.sem_eq_true,and_iff_right (reduce_formed width)]
  constructor
  · intro h
    obtain ⟨x,accepted,same⟩ := List.mem_map.mp h
    have pair := List.mem_filter.mp accepted
    have p := (test_iff _ _).mp (choose_valid width).2 x pair.1 w live same
    exact p.symm.trans pair.2
  · intro h
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨live,h⟩,rfl⟩

abbrev Tables := CSP Table Nat

def normalize (f : Tables) : Tables := f.map reduce

theorem normalize_eval {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (a : Nat → Bool) :
    (normalize f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  simp only [normalize,CSP.eval,List.all_eq_true,List.forall_mem_map]
  exact forall₂_congr fun c hc => reduce_point (width c hc) a

theorem normalize_sat {f : Tables} (width : ∀ c∈f, c.scope.length≤3) :
    (normalize f).Satisfiable Table.sem ↔ f.Satisfiable Table.sem :=
  exists_congr (normalize_eval width)

theorem normalize_vars (f : Tables) : List.Sublist (normalize f).vars f.vars := by
  simp only [normalize,CSP.vars,List.flatMap_map]
  exact List.Sublist.flatMap_right _ (fun c _ => reduce_scope c)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Support
