import ResidualPhaseAlias

/-! Recover an exact two-input Boolean definition from mandatory clauses. -/
namespace CanonicalResidual.PhaseJoin.Gate

open Cslib.Logic.PL
open Bucket (Query names)

abbrev Ports := Nat × Nat
abbrev Table := (Bool × Bool) × (Bool × Bool)
abbrev Binding := Nat × (Ports × Table)
abbrev Probe := Query × Ports

def blocksLit (p : Probe) (x y z : Bool) (l : Literal Nat) : Bool :=
  (l == (p.1.2,!z)) || (l == (p.2.1,!x)) || (l == (p.2.2,!y))

def blocked (p : Probe) (x y z : Bool) : Bool :=
  (Alias.frames p.1.1).any fun row => row.all (blocksLit p x y z)

def complete (p : Probe) (x y : Bool) : Bool := blocked p x y false || blocked p x y true

def accepted (p : Probe) : Bool :=
  (decide (p.2.1 < p.2.2) && decide (p.2.2 < p.1.2)) &&
    ((complete p false false && complete p false true) &&
      (complete p true false && complete p true true))

def rows (f : Bool → Bool → Bool) : Table := ((f false false,f false true),(f true false,f true true))

def read (t : Table) (x y : Bool) : Bool :=
  if x then (if y then t.2.2 else t.2.1) else (if y then t.1.2 else t.1.1)

@[simp] theorem read_rows (f : Bool → Bool → Bool) (x y : Bool) : read (rows f) x y = f x y := by
  cases x <;> cases y <;> rfl

def binding (p : Probe) : Binding := (p.1.2,p.2,rows fun x y => blocked p x y false)

def value (g : Binding) (a : Nat → Bool) : Bool := read g.2.2 (a g.2.1.1) (a g.2.1.2)

def Valid (net : Network) (g : Binding) : Prop :=
  g.2.1.1 < g.1 ∧ g.2.1.2 < g.1 ∧ ∀ a, eval net a = true → a g.1 = value g a

private theorem frame_true {net : Network} {a : Nat → Bool} (model : eval net a = true)
    {r : Clause Nat} (present : r ∈ Alias.frames net) : r.eval a = true := by
  obtain ⟨f,seen,inside⟩ := List.mem_flatMap.mp present
  have check := List.all_eq_true.mp model f seen
  simp only [evalFactor,Bool.and_eq_true] at check
  exact (CNF.eval_eq_true_iff ..).mp check.1 r inside

theorem blocked_sound {p : Probe} {a : Nat → Bool} (model : eval p.1.1 a = true)
    {z : Bool} (blockedHere : blocked p (a p.2.1) (a p.2.2) z = true) : a p.1.2 ≠ z := by
  intro opposite
  obtain ⟨r,source,allFalse⟩ := List.any_eq_true.mp blockedHere
  obtain ⟨l,present,satisfied⟩ := (Clause.eval_eq_true_iff ..).mp (frame_true model source)
  have lit := List.all_eq_true.mp allFalse l present
  simp only [blocksLit,Bool.or_eq_true,beq_iff_eq] at lit
  have impossible (b : Bool) : b ≠ !b := by cases b <;> decide
  rcases lit with (rfl | rfl) | rfl
  · exact impossible z (opposite.symm.trans satisfied)
  · exact impossible _ satisfied
  · exact impossible _ satisfied

private theorem complete_at {p : Probe} (fits : accepted p = true) (x y : Bool) : complete p x y = true := by
  simp only [accepted,Bool.and_eq_true] at fits
  cases x <;> cases y
  · exact fits.2.1.1
  · exact fits.2.1.2
  · exact fits.2.2.1
  · exact fits.2.2.2

theorem accepted_valid {p : Probe} (fits : accepted p = true) : Valid p.1.1 (binding p) := by
  have order := fits
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at order
  refine ⟨order.1.1.trans order.1.2,order.1.2,fun a model => ?_⟩
  change a p.1.2 = read (rows fun x y => blocked p x y false) (a p.2.1) (a p.2.2)
  rw [read_rows]
  cases h : blocked p (a p.2.1) (a p.2.2) false
  · have noTrue : blocked p (a p.2.1) (a p.2.2) true = true := by
      simpa [complete,h] using complete_at fits (a p.2.1) (a p.2.2)
    exact Bool.eq_false_iff.mpr (blocked_sound model noTrue)
  · exact Bool.eq_true_of_not_eq_false (blocked_sound model h)

def applyBinding (a : Nat → Bool) (g : Binding) : Nat → Bool :=
  Function.update a g.1 (value g a)

def fill (gs : List Binding) (a : Nat → Bool) : Nat → Bool := gs.foldl applyBinding a

def Ordered (gs : List Binding) : Prop := gs.Pairwise fun g h => g.1 ≤ h.1

def writes (gs : List Binding) : List Nat := gs.map Prod.fst

theorem fill_outside {gs : List Binding} (a : Nat → Bool) {v : Nat} (off : v ∉ writes gs) :
    fill gs a v = a v := by
  induction gs generalizing a with
  | nil => rfl
  | cons g rest ih =>
    have away : v ≠ g.1 := fun eq => off (List.mem_cons.mpr (.inl eq))
    have later : v ∉ writes rest := fun mem => off (List.mem_cons_of_mem _ mem)
    change fill rest (applyBinding a g) v = a v
    rw [ih _ later,applyBinding,Function.update_of_ne away]

theorem fill_model {gs : List Binding} {net : Network} {a b : Nat → Bool}
    (ordered : Ordered gs) (valid : ∀ g ∈ gs, Valid net g) (model : eval net b = true)
    (outside : ∀ v, v ∉ writes gs → b v = a v) : fill gs a = b := by
  induction gs generalizing a with
  | nil => exact funext fun v => (outside v List.not_mem_nil).symm
  | cons head rest ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨left,right,law⟩ := valid head List.mem_cons_self
    have readOutside (v : Nat) (smaller : v < head.1) : v ∉ writes (head::rest) := by
      intro written
      obtain ⟨g,seen,eq⟩ := List.mem_map.mp written
      rcases List.mem_cons.mp seen with rfl | later
      · omega
      · have after := before g later
        omega
    have leftEq := outside _ (readOutside _ left)
    have rightEq := outside _ (readOutside _ right)
    have bit : b head.1 = value head a := by
      rw [law b model]
      simp only [value,leftEq,rightEq]
    apply ih tail (fun g seen => valid g (List.mem_cons_of_mem _ seen))
    intro v away
    by_cases here : v = head.1
    · simpa [applyBinding,here] using bit
    · change b v = Function.update a head.1 (value head a) v
      rw [Function.update_of_ne here]
      exact outside v fun seen => (List.mem_cons.mp seen).elim here away

def residual (net : Network) (gs : List Binding) (a : Nat → Bool) : Bool := eval net (fill gs a)

theorem residual_exact {net : Network} {gs : List Binding} (ordered : Ordered gs)
    (valid : ∀ g ∈ gs, Valid net g) (a : Nat → Bool) :
    residual net gs a = true ↔ ∃ b : Nat → Bool, (∀ v, v ∉ writes gs → b v = a v) ∧ eval net b = true := by
  constructor
  · exact fun success => ⟨fill gs a,fun _ => fill_outside a,success⟩
  · rintro ⟨b,agrees,model⟩
    rwa [residual,fill_model ordered valid model agrees]

def pairs (vs : List Nat) : List Ports := vs.flatMap fun u => vs.map (u,·)

def choose (q : Query) : Option Ports := (pairs (names q.1)).find? fun p => accepted (q,p)

def offer (q : Query) : List Binding :=
  (choose q).elim [] (fun p => [binding (q,p)])

def orderedNames (net : Network) : List Nat := (names net).insertionSort (· ≤ ·)

def discover (net : Network) : List Binding := (orderedNames net).flatMap fun v => offer (net,v)

theorem offer_spec {q : Query} {g : Binding} (inList : g ∈ offer q) : g.1 = q.2 ∧ Valid q.1 g := by
  unfold offer at inList
  cases hit : choose q with
  | none => simp [hit] at inList
  | some p =>
    have eq : g = binding (q,p) := by simpa [hit] using inList
    subst g
    exact ⟨rfl,accepted_valid (List.find?_some (p := fun p => accepted (q,p)) hit)⟩

theorem discover_valid {net : Network} {g : Binding} (found : g ∈ discover net) : Valid net g := by
  obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp found
  exact (offer_spec seen).2

theorem ordered_flatMap (emit : Nat → List Binding) (vs : List Nat) (sorted : vs.Pairwise (· ≤ ·))
    (single : ∀ v, (emit v).length ≤ 1) (target : ∀ v g, g ∈ emit v → g.1 = v) :
    Ordered (vs.flatMap emit) := by
  induction vs with
  | nil => exact List.Pairwise.nil
  | cons v rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    apply List.pairwise_append.mpr
    refine ⟨?_,ih tail,?_⟩
    · have count := single v
      cases eq : emit v with
      | nil => exact List.Pairwise.nil
      | cons g rest =>
        have len : rest.length + 1 ≤ 1 := by simpa only [eq,List.length_cons] using count
        have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
        simp [empty]
    · intro g left h right
      obtain ⟨w,seen,fromTail⟩ := List.mem_flatMap.mp right
      rw [target v g left,target w h fromTail]
      exact head w seen

theorem discover_ordered (net : Network) : Ordered (discover net) :=
  ordered_flatMap (fun v => offer (net,v)) _
    (List.pairwise_insertionSort (r := (· ≤ ·)) (names net))
    (fun v => by unfold offer; cases choose (net,v) <;> simp)
    (fun _ _ seen => (offer_spec seen).1)

def compiled (net : Network) (a : Nat → Bool) : Bool := residual net (discover net) a

theorem compiled_exact (net : Network) (a : Nat → Bool) : compiled net a = true ↔
    ∃ b : Nat → Bool, (∀ v, v ∉ writes (discover net) → b v = a v) ∧ eval net b = true :=
  residual_exact (discover_ordered net) (fun _ => discover_valid) a

end CanonicalResidual.PhaseJoin.Gate

#print axioms CanonicalResidual.PhaseJoin.Gate.accepted_valid
#print axioms CanonicalResidual.PhaseJoin.Gate.residual_exact
#print axioms CanonicalResidual.PhaseJoin.Gate.compiled_exact
