import ResidualGuardedParityDelayedFactoredMerge

/-! Check shared parity rows by combining local contributions over disjoint scopes. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL Cslib.Complexity

abbrev Bits := List Bool

def words : Nat → List Bits
  | 0 => [[]]
  | r+1 => (words r).flatMap fun s => [false::s,true::s]

theorem words_exact (r : Nat) (s : Bits) : s ∈ words r ↔ s.length = r := by
  induction r generalizing s with
  | zero => simp [words,List.length_eq_zero_iff]
  | succ r ih =>
    cases s with
    | nil => simp [words]
    | cons b s => cases b <;> simp [words,ih]

theorem words_length (r : Nat) : (words r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have size (ss : List Bits) : (ss.flatMap fun s => [false::s,true::s]).length = ss.length*2 := by
      induction ss with
      | nil => rfl
      | cons s ss ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]; omega
    rw [words,size,ih,pow_succ]

theorem words_nodup (r : Nat) : (words r).Nodup := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    rw [words,List.nodup_flatMap]
    refine ⟨fun s _ => by simp,?_⟩
    apply ih.imp
    intro x y ne z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hz with rfl | rfl <;> simpa using ne

def restrict (ns : List Nat) (e : Eqn) : List Nat := e.vars.filter (ns.contains ·)

def value (ns : List Nat) (e : Eqn) (a : Assignment) : Bool := ((restrict ns e).map a).sum

def signature (ns : List Nat) (G : Equations) (a : Assignment) : Bits :=
  G.map (fun e => value ns e a)

def zeros (G : Equations) : Bits := G.map (fun _ => false)

def add : Bits → Bits → Bits := List.zipWith (·+·)

def pins (ns : List Nat) (G : Equations) (s : Bits) : Equations :=
  G.zipWith (fun e b => ⟨restrict ns e,b⟩) s

theorem pins_exact (ns : List Nat) (G : Equations) (s : Bits) (same : G.length = s.length)
    (a : Assignment) : (pins ns G s).Holds a ↔ signature ns G a = s := by
  induction G generalizing s with
  | nil => cases s <;> simp_all [pins,signature,AffineSystem.Holds]
  | cons e G ih =>
    cases s with
    | nil => simp at same
    | cons b s =>
      have eq : G.length = s.length := Nat.succ.inj same
      simp only [pins,signature,List.zipWith_cons_cons,List.map_cons,AffineSystem.Holds,
        List.forall_mem_cons,List.cons.injEq]
      exact and_congr Iff.rfl (ih s eq)

def feasible (f : Factor) (G : Equations) (s : Bits) : Bool :=
  f.2.any (fun F => XORSAT.solve (F++pins f.1 G s))

def localTable (G : Equations) (f : Factor) : List Bits :=
  (words G.length).filter (feasible f G)

private theorem holds_rows_append (F G : Equations) (a : Assignment) :
    (F++G).Holds a ↔ F.Holds a ∧ G.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

theorem localTable_exact (G : Equations) (f : Factor) (s : Bits) :
    s ∈ localTable G f ↔ ∃ a, Local f a ∧ signature f.1 G a = s := by
  simp only [localTable,List.mem_filter,words_exact,feasible,List.any_eq_true]
  constructor
  · rintro ⟨size,F,hF,sat⟩
    obtain ⟨a,holds⟩ := (XORSAT.solve_eq_true_iff _).mp sat
    obtain ⟨onF,onPins⟩ := (holds_rows_append ..).mp holds
    exact ⟨a,⟨F,hF,onF⟩,(pins_exact _ _ _ size.symm _).mp onPins⟩
  · rintro ⟨a,⟨F,hF,ok⟩,rfl⟩
    have size : (signature f.1 G a).length = G.length := List.length_map _
    exact ⟨size,F,hF,(XORSAT.solve_eq_true_iff _).mpr
      ⟨a,(holds_rows_append ..).mpr ⟨ok,(pins_exact _ _ _ size.symm _).mpr rfl⟩⟩⟩

theorem localTable_bound (G : Equations) (f : Factor) : (localTable G f).length ≤ 2^G.length :=
  (List.length_filter_le _ _).trans_eq (words_length _)

private theorem value_empty (e : Eqn) (a : Assignment) : value [] e a = false := by
  simp [value,restrict,Bool.zero_eq_false]

private theorem split_value (xs ys : List Nat) (a : Assignment)
    (apart : ∀ v ∈ xs, v ∉ ys) (vs : List Nat) :
    (((vs.filter ((xs++ys).contains ·)).map a).sum) =
      ((vs.filter (xs.contains ·)).map a).sum + ((vs.filter (ys.contains ·)).map a).sum := by
  induction vs with
  | nil => simp
  | cons v rest ih =>
    simp at ih
    by_cases x : v ∈ xs
    · have y : v ∉ ys := apart v x
      simp [x,y,ih,add_assoc]
    · by_cases y : v ∈ ys
      · simp [x,y,ih,add_left_comm]
      · simp [x,y,ih]

theorem signature_append (G : Equations) (xs ys : List Nat) (a : Assignment)
    (apart : ∀ v ∈ xs, v ∉ ys) :
    signature (xs++ys) G a = add (signature xs G a) (signature ys G a) := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    simp only [signature,List.map_cons,add,List.zipWith_cons_cons]
    exact congrArg₂ List.cons (split_value xs ys a apart e.vars) ih

private theorem signature_agrees (G : Equations) (ns : List Nat) {a b : Assignment}
    (same : ∀ v ∈ ns, a v = b v) : signature ns G a = signature ns G b := by
  apply List.map_congr_left
  intro e _
  unfold value restrict
  rw [List.map_congr_left (fun v hv => same v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2))]

private def pairs (xs ys : List Bits) : List Bits :=
  xs.flatMap (fun x => ys.map (add x))

def table (G : Equations) : Body → List Bits
  | [] => [zeros G]
  | f::fs => (pairs (localTable G f) (table G fs)).dedup

theorem table_exact (G : Equations) (fs : Body) (valid : Valid fs) (s : Bits) :
    s ∈ table G fs ↔ ∃ a, Holds fs a ∧ signature (support fs) G a = s := by
  induction fs generalizing s with
  | nil =>
    have sig (a : Assignment) : signature (support []) G a = zeros G := by
      apply List.map_congr_left
      exact fun _ _ => value_empty _ _
    simp only [table,List.mem_singleton,sig]
    exact ⟨fun h => ⟨fun _ => false,by simp [Holds],h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  | cons f fs ih =>
    obtain ⟨scopedF,apart,rest⟩ := valid_cons.mp valid
    have separate (v : Nat) (inside : v ∈ f.1) : v ∉ support fs := by
      intro h
      obtain ⟨g,hg,seen⟩ := mem_support.mp h
      exact apart g hg inside seen
    have split (a : Assignment) :
        signature (support (f::fs)) G a = add (signature f.1 G a) (signature (support fs) G a) :=
      signature_append G f.1 (support fs) a separate
    simp only [table,List.mem_dedup,pairs,List.mem_flatMap,List.mem_map,localTable_exact,ih rest]
    constructor
    · rintro ⟨x,⟨a,here,haveX⟩,y,⟨b,there,haveY⟩,rfl⟩
      let c := mix f.1 a b
      have sameF : ∀ v ∈ f.1, c v = a v := fun v hv => by simp [c,mix,hv]
      have sameRest : ∀ v ∈ support fs, c v = b v := by
        intro v hv
        have outside : v ∉ f.1 := fun inside => separate v inside hv
        simp [c,mix,outside]
      refine ⟨c,(holds_cons f fs c).mpr ⟨(local_congr scopedF sameF).mpr here,?_⟩,?_⟩
      · intro g hg
        exact (local_congr (rest.1 g hg) (fun v hv => sameRest v (mem_support.mpr ⟨g,hg,hv⟩))).mpr (there g hg)
      · rw [split,signature_agrees G _ sameF,signature_agrees G _ sameRest,haveX,haveY]
    · rintro ⟨a,body,atS⟩
      obtain ⟨one,other⟩ := (holds_cons f fs a).mp body
      exact ⟨_,⟨a,one,rfl⟩,_,⟨a,other,rfl⟩,(split a).symm.trans atS⟩

theorem table_bound (G : Equations) (fs : Body) (valid : Valid fs) :
    (table G fs).length ≤ 2^G.length := by
  cases fs with
  | nil => simpa only [table,List.length_singleton] using Nat.one_le_two_pow (n := G.length)
  | cons f fs =>
    have submitted (s : Bits) (h : s ∈ table G (f::fs)) : s ∈ words G.length := by
      obtain ⟨a,_,rfl⟩ := (table_exact G (f::fs) valid s).mp h
      exact (words_exact _ _).mpr (List.length_map _)
    have nodup : (table G (f::fs)).Nodup := List.nodup_dedup _
    simpa only [words_length] using List.Nodup.length_le_of_subset nodup submitted

private theorem pair_length (xs ys : List Bits) : (pairs xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    simp only [ih,Nat.succ_mul,Nat.add_comm]

theorem candidates_bound (G : Equations) (f : Factor) (fs : Body) (valid : Valid fs) :
    (pairs (localTable G f) (table G fs)).length ≤ 4^G.length := by
  rw [pair_length]
  exact (Nat.mul_le_mul (localTable_bound G f) (table_bound G fs valid)).trans_eq (by rw [← Nat.mul_pow])

def free (G : Equations) (fs : Body) : Factor :=
  ((XORSAT.labels G).filter (fun v => !(support fs).contains v),[[]])

private theorem withFree_valid (G : Equations) (fs : Body) (valid : Valid fs) :
    Valid (fs++[free G fs]) := by
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with h | one
    · exact valid.1 f h
    · obtain rfl := List.mem_singleton.mp one
      intro F hF
      obtain rfl := List.mem_singleton.mp hF
      simp [Affine.scope]
  · apply List.pairwise_append.mpr
    refine ⟨valid.2,by simp,?_⟩
    intro f hf g hg v hv hw
    obtain rfl := List.mem_singleton.mp hg
    have outside : v ∉ support fs := by simpa using (List.mem_filter.mp hw).2
    exact outside (mem_support.mpr ⟨f,hf,hv⟩)

private theorem free_exact (G : Equations) (fs : Body) (a : Assignment) :
    Holds (fs++[free G fs]) a ↔ Holds fs a := by
  rw [holds_append]
  simp [Holds,Local,free,AffineSystem.Holds]

private theorem full_signature (G : Equations) (fs : Body) (a : Assignment) :
    signature (support (fs++[free G fs])) G a = G.map (fun e => (e.vars.map a).sum) := by
  apply List.map_congr_left
  intro e he
  unfold value restrict
  have keep : e.vars.filter ((support (fs++[free G fs])).contains ·) = e.vars := by
    apply List.filter_eq_self.mpr
    intro v hv
    apply List.contains_iff_mem.mpr
    by_cases inside : v ∈ support fs
    · obtain ⟨f,hf,has⟩ := mem_support.mp inside
      exact mem_support.mpr ⟨f,List.mem_append_left _ hf,has⟩
    · have fresh : v ∈ (free G fs).1 := by simp [free,inside,XORSAT.mem_labels.mpr ⟨e,he,hv⟩]
      exact mem_support.mpr ⟨free G fs,List.mem_append_right _ List.mem_cons_self,fresh⟩
  rw [keep]

theorem rhs_exact (G : Equations) (a : Assignment) :
    G.map (fun e => (e.vars.map a).sum) = G.map AffineEquation.rhs ↔ G.Holds a := by
  induction G with
  | nil => simp [AffineSystem.Holds]
  | cons e G ih =>
    simp only [List.map_cons,List.cons.injEq]
    rw [ih]
    simp only [AffineSystem.Holds,List.forall_mem_cons,AffineEquation.Holds]

def acceptsRows (G : Equations) (fs : Body) : Bool :=
  (table G (fs++[free G fs])).contains (G.map AffineEquation.rhs)

theorem completed_exact (G : Equations) (fs : Body) (valid : Valid fs) (s : Bits) :
    s ∈ table G (fs++[free G fs]) ↔
      ∃ a, Holds fs a ∧ G.map (fun e => (e.vars.map a).sum) = s := by
  rw [table_exact G _ (withFree_valid G fs valid)]
  simp only [free_exact,full_signature]

theorem acceptsRows_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    acceptsRows G fs = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  rw [acceptsRows,List.contains_iff_mem,completed_exact G fs valid]
  simp only [rhs_exact]

theorem acceptsRows_table_bound (G : Equations) (fs : Body) (valid : Valid fs) :
    (table G (fs++[free G fs])).length ≤ 2^G.length :=
  table_bound G _ (withFree_valid G fs valid)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.table_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.table_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.candidates_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.acceptsRows_exact
