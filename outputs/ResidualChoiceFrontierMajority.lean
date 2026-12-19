import ResidualChoiceFrontierLocalWitnessNative

/-! Preserve small projection arity through coordinatewise majority closure. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority

open BlockSummary (agrees)

def vote (x y z : Value) : Value :=
  if x == y || x == z then x else if y == z then y else some false

@[simp] theorem vote_left (x y : Value) : vote x x y = x := by simp [vote]
@[simp] theorem vote_middle (x y : Value) : vote x y x = x := by simp [vote]
@[simp] theorem vote_right (x y : Value) : vote x y y = y := by
  by_cases same : x = y <;> simp [vote,same]

def combine (a b c : Assignment) : Assignment := fun v => vote (a v) (b v) (c v)

def Closed (R : Assignment → Prop) : Prop :=
  ∀ a b c,R a → R b → R c → R (combine a b c)

def TableClosed (t : Table) : Prop := Closed (fun a => eval t a = true)

theorem holds_closed {ts : Network} (preserve : ∀ t ∈ ts,TableClosed t) : Closed (Holds ts) := by
  intro a b c ha hb hc t ht
  exact preserve t ht a b c (ha t ht) (hb t ht) (hc t ht)

/-- A majority operation may depend on the variable, while keeping the two-equal laws. -/
structure Operations where
  apply : Nat → Value → Value → Value → Value
  left : ∀ v x y,apply v x x y = x
  middle : ∀ v x y,apply v x y x = x
  right : ∀ v x y,apply v x y y = y

def fixedOperations : Operations := ⟨fun _ => vote,fun _ => vote_left,fun _ => vote_middle,fun _ => vote_right⟩

def combineBy (op : Operations) (a b c : Assignment) : Assignment :=
  fun v => op.apply v (a v) (b v) (c v)

def ClosedBy (op : Operations) (R : Assignment → Prop) : Prop :=
  ∀ a b c,R a → R b → R c → R (combineBy op a b c)

def TableClosedBy (op : Operations) (t : Table) : Prop :=
  ClosedBy op (fun a => eval t a = true)

theorem two_local_by {op : Operations} {R : Assignment → Prop} (closed : ClosedBy op R) (ns : List Nat) (target : Assignment)
    (localFit : ∀ sub : List Nat, sub ⊆ ns → sub.length ≤ 2 → ∃ a,R a ∧ agrees sub a target) :
    ∃ a,R a ∧ agrees ns a target := by
  have step (n : Nat) : ∀ ks : List Nat,ks.length = n →
      (∀ sub : List Nat,sub ⊆ ks → sub.length ≤ 2 → ∃ a,R a ∧ agrees sub a target) →
      ∃ a,R a ∧ agrees ks a target := by
    induction n using Nat.strong_induction_on with
    | ind n recurse =>
      intro ks size offered
      by_cases small : ks.length ≤ 2
      · exact offered ks (fun _ h => h) small
      · rcases ks with _ | ⟨u, _ | ⟨v, _ | ⟨w,tail⟩⟩⟩
        · simp at small
        · simp at small
        · simp at small
        · have shrink (k : List Nat) (lt : k.length < n) (sub : k ⊆ u::v::w::tail) :
              ∃ a,R a ∧ agrees k a target :=
            recurse k.length lt k rfl (fun j hj width => offered j (fun _ hu => sub (hj hu)) width)
          obtain ⟨a,ha,fitA⟩ := shrink (u::v::tail) (by simp at size ⊢; omega) (by
            intro x hx
            simp only [List.mem_cons] at hx ⊢
            tauto)
          obtain ⟨b,hb,fitB⟩ := shrink (u::w::tail) (by simp at size ⊢; omega) (by
            intro x hx
            simp only [List.mem_cons] at hx ⊢
            tauto)
          obtain ⟨c,hc,fitC⟩ := shrink (v::w::tail) (by simp at size ⊢; omega) (by
            intro x hx
            simp only [List.mem_cons] at hx ⊢
            tauto)
          refine ⟨combineBy op a b c,closed a b c ha hb hc,?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with equal | equal | equal | other
          · rw [equal]
            simp only [combineBy,fitA u List.mem_cons_self,fitB u List.mem_cons_self,op.left]
          · rw [equal]
            simp only [combineBy,fitA v (List.mem_cons_of_mem _ List.mem_cons_self),fitC v List.mem_cons_self,op.middle]
          · rw [equal]
            simp only [combineBy,fitB w (List.mem_cons_of_mem _ List.mem_cons_self),
              fitC w (List.mem_cons_of_mem _ List.mem_cons_self),op.right]
          · simp [combineBy,fitA x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ other)),
              fitB x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ other)),op.left]
  exact step ns.length ns rfl localFit

theorem two_local {R : Assignment → Prop} (closed : Closed R) (ns : List Nat) (target : Assignment)
    (localFit : ∀ sub : List Nat, sub ⊆ ns → sub.length ≤ 2 → ∃ a,R a ∧ agrees sub a target) :
    ∃ a,R a ∧ agrees ns a target :=
  two_local_by (op := fixedOperations) closed ns target localFit

theorem project_closed_by {op : Operations} {t : Table} {ns : List Nat} (base : TableClosedBy op t) (sub : ns ⊆ t.1) :
    TableClosedBy op (RowProjection.project t ns) := by
  intro a b c ha hb hc
  obtain ⟨a',left,yes⟩ := (RowProjection.project_exact sub a).mp ha
  obtain ⟨b',mid,good⟩ := (RowProjection.project_exact sub b).mp hb
  obtain ⟨c',right,last⟩ := (RowProjection.project_exact sub c).mp hc
  refine (RowProjection.project_exact sub (combineBy op a b c)).mpr
    ⟨combineBy op a' b' c',fun v hv => ?_,base a' b' c' yes good last⟩
  simp [combineBy,left v hv,mid v hv,right v hv]

theorem project_closed {t : Table} {ns : List Nat} (base : TableClosed t) (sub : ns ⊆ t.1) :
    TableClosed (RowProjection.project t ns) :=
  project_closed_by (op := fixedOperations) base sub

def pairKeys (t : Table) : List (List Nat) := ConsequenceClosure.shortWords t.1.dedup 2

def pairs (t : Table) : Network := (pairKeys t).map (RowProjection.project t)

theorem pair_properties {t u : Table} (present : u ∈ pairs t) :
    u.1 ⊆ t.1 ∧ u.1.length ≤ 2 ∧ ∃ ns,u = RowProjection.project t ns := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp present
  have ⟨small,sub⟩ := ConsequenceClosure.mem_shortWords.mp hb
  exact ⟨fun _ used => List.mem_dedup.mp (sub used),small,b,rfl⟩

theorem pairs_closed_by {op : Operations} {t u : Table} (base : TableClosedBy op t) (present : u ∈ pairs t) : TableClosedBy op u := by
  obtain ⟨sub,_,b,rfl⟩ := pair_properties present
  exact project_closed_by base sub

theorem pairs_exact_by {op : Operations} {t : Table} (base : TableClosedBy op t) (a : Assignment) :
    Holds (pairs t) a ↔ eval t a = true := by
  constructor
  · intro all
    obtain ⟨b,good,same⟩ := two_local_by base t.1 a (by
      intro ns sub small
      obtain ⟨x,agreed,valid⟩ := (RowProjection.project_exact sub a).mp (all _ (List.mem_map_of_mem
        (ConsequenceClosure.mem_shortWords.mpr ⟨small,fun _ h => List.mem_dedup.mpr (sub h)⟩)))
      exact ⟨x,valid,agreed⟩)
    exact (eval_congr (fun v hv => (same v hv).symm)).trans good
  · intro good u present
    obtain ⟨sub,_,b,rfl⟩ := pair_properties present
    exact (RowProjection.project_exact sub a).mpr ⟨a,fun _ _ => rfl,good⟩

theorem pairs_closed {t u : Table} (base : TableClosed t) (present : u ∈ pairs t) : TableClosed u :=
  pairs_closed_by (op := fixedOperations) base present

theorem pairs_exact {t : Table} (base : TableClosed t) (a : Assignment) :
    Holds (pairs t) a ↔ eval t a = true :=
  pairs_exact_by (op := fixedOperations) base a

def check (t : Table) : Bool :=
  let rs := RowProjection.rows t
  rs.all fun x => rs.all fun y => rs.all fun z =>
    eval t (combine (read t.1 x) (read t.1 y) (read t.1 z))

theorem check_iff (t : Table) : check t = true ↔ TableClosed t := by
  constructor
  · intro tested a b c goodA goodB goodC
    have readGood := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp tested _ (RowProjection.rows_include goodA))
        _ (RowProjection.rows_include goodB)) _ (RowProjection.rows_include goodC)
    have same (v : Nat) (used : v ∈ t.1) :
        combine a b c v = combine (read t.1 (t.1.map a)) (read t.1 (t.1.map b)) (read t.1 (t.1.map c)) v := by
      simp [combine,read_map used]
    exact (eval_congr same).trans readGood
  · intro closed
    exact List.all_eq_true.mpr fun _ x => List.all_eq_true.mpr fun _ y =>
      List.all_eq_true.mpr fun _ z =>
        closed _ _ _ (RowProjection.rows_valid x) (RowProjection.rows_valid y) (RowProjection.rows_valid z)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority
