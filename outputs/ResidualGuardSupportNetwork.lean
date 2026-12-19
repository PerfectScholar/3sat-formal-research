import ResidualGuardSupport

namespace CanonicalResidual.GuardSupport

open Cslib.Logic.PL

abbrev Wire (α : Type) := α ⊕ (Nat ⊕ Nat)

def pin (p : α) : Wire α := .inl p
def ready (i : Nat) : Wire α := .inr (.inl i)
def carry (i : Nat) : Wire α := .inr (.inr i)

def gateRows (r : List α) (i : Nat) : CNF (Wire α) :=
  (r.map fun p => [(pin p, false), (ready i, true)]) ++
    [[(ready i, false), (carry i, false), (carry (i + 1), true)]]

def network (rs : List (List α)) : CNF (Wire α) :=
  [[(carry 0, true)], [(carry rs.length, false)]] ++
    rs.zipIdx.flatMap (fun (r, i) => gateRows r i)

theorem gateRows_exact (r : List α) (i : Nat) (a : Wire α → Bool) :
    (gateRows r i).eval a = true ↔
      (∀ p ∈ r, a (pin p) = true → a (ready i) = true) ∧
      (a (ready i) = true → a (carry i) = true → a (carry (i + 1)) = true) := by
  have input (p : α) : Clause.eval a [(pin p, false), (ready i, true)] = true ↔
      (a (pin p) = true → a (ready i) = true) := by
    cases hp : a (pin p) <;> simp [Clause.eval_cons, Literal.eval, hp]
  have merge : Clause.eval a [(ready i, false), (carry i, false), (carry (i + 1), true)] = true ↔
      (a (ready i) = true → a (carry i) = true → a (carry (i + 1)) = true) := by
    cases h₁ : a (ready i) <;> cases h₂ : a (carry i) <;> simp [Clause.eval_cons, Literal.eval, h₁, h₂]
  rw [CNF.eval_eq_true_iff]
  simp only [gateRows, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton, input, merge]

theorem network_exact (rs : List (List α)) (a : Wire α → Bool) :
    (network rs).eval a = true ↔
      a (carry 0) = true ∧ a (carry rs.length) = false ∧
      ∀ i (h : i < rs.length),
        (∀ p ∈ rs[i], a (pin p) = true → a (ready i) = true) ∧
        (a (ready i) = true → a (carry i) = true → a (carry (i + 1)) = true) := by
  have flat (cs : List (List α × Nat)) (g : (List α × Nat) → CNF (Wire α)) :
      (∀ c ∈ cs.flatMap g, c.eval a = true) ↔ ∀ z ∈ cs, (g z).eval a = true := by
    simp only [CNF.eval_eq_true_iff, List.mem_flatMap]
    exact ⟨fun ok z hz c hc => ok c ⟨z, hz, hc⟩,
      fun ok c ⟨z, hz, hc⟩ => ok z hz c hc⟩
  have connections : (network rs).eval a = true ↔
      a (carry 0) = true ∧ a (carry rs.length) = false ∧
      ∀ z ∈ rs.zipIdx, (gateRows z.1 z.2).eval a = true := by
    unfold network
    rw [CNF.eval_eq_true_iff, List.forall_mem_append, flat]
    simp [Clause.eval_cons, Literal.eval, and_assoc]
  rw [connections]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro each i h
    have used : (rs[i], i) ∈ rs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h)
    exact (gateRows_exact ..).mp (each _ used)
  · rintro each ⟨r, i⟩ used
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp used)
    exact (gateRows_exact ..).mpr (each i h)

def ForcesConflict (rs : List (List α)) (seeds : Finset α) : Prop :=
  ¬ ∃ a : Wire α → Bool, (network rs).eval a = true ∧ ∀ p ∈ seeds, a (pin p) = true

private def hits {α : Type} [DecidableEq α] (seeds : Finset α) (r : List α) : Bool :=
  r.any (fun p => decide (p ∈ seeds))

private theorem all_hits {α : Type} [DecidableEq α] (rs : List (List α)) (seeds : Finset α) :
    rs.all (hits seeds) = true ↔ Covers rs seeds := by
  simp [hits, Covers, List.all_eq_true, List.any_eq_true]

theorem forcesConflict_iff_covers {α : Type} [DecidableEq α] (rs : List (List α)) (seeds : Finset α) :
    ForcesConflict rs seeds ↔ Covers rs seeds := by
  classical
  constructor
  · intro fails
    by_contra missed
    let a : Wire α → Bool
      | .inl p => decide (p ∈ seeds)
      | .inr (.inl i) => (rs[i]?.map (hits seeds)).getD false
      | .inr (.inr i) => (rs.take i).all (hits seeds)
    have rowReady (i : Nat) (h : i < rs.length) : a (ready i) = hits seeds rs[i] := by
      simp [a, ready, List.getElem?_eq_getElem h]
    apply fails
    refine ⟨a, (network_exact rs a).mpr ⟨rfl, ?_, ?_⟩, fun p hp => by simpa [a, pin] using hp⟩
    · simpa [a, carry, ← all_hits] using missed
    · intro i h
      rw [rowReady i h]
      constructor
      · intro p used chosen
        exact List.any_eq_true.mpr ⟨p, used, chosen⟩
      · intro met prev
        change (rs.take (i+1)).all (hits seeds) = true
        rw [List.take_succ_eq_append_getElem h, List.all_append, Bool.and_eq_true]
        exact ⟨prev, by simpa using met⟩
  · rintro all ⟨a, model, chosen⟩
    obtain ⟨start, finish, gates⟩ := (network_exact rs a).mp model
    have step (i : Nat) (bound : i ≤ rs.length) : a (carry i) = true := by
      induction i with
      | zero => exact start
      | succ i ih =>
        have h : i < rs.length := Nat.lt_of_succ_le bound
        obtain ⟨p, located, marked⟩ := all rs[i] (List.getElem_mem h)
        obtain ⟨trigger, merge⟩ := gates i h
        exact merge (trigger p located (chosen p marked)) (ih h.le)
    rw [step rs.length le_rfl] at finish
    contradiction

theorem network_width (rs : List (List α)) : ∀ c ∈ network rs, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with endPoint | fromGate
  · rcases List.mem_cons.mp endPoint with rfl | second
    · simp
    · obtain rfl := List.mem_singleton.mp second
      simp
  · obtain ⟨⟨r, i⟩, _, inShape⟩ := List.mem_flatMap.mp fromGate
    rcases List.mem_append.mp inShape with fromPin | merge
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp fromPin
      simp
    · obtain rfl := List.mem_singleton.mp merge
      simp

theorem network_size (rs : List (List α)) :
    (network rs).length = 2 + rs.length + (rs.map List.length).sum := by
  have flat (rows : List (List α)) (start : Nat) :
      (rows.zipIdx start |>.flatMap (fun (r, i) => gateRows r i)).length =
        rows.length + (rows.map List.length).sum := by
    induction rows generalizing start with
    | nil => simp
    | cons row rest ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih]
      simp [gateRows]
      omega
  simp only [network, List.length_append, List.length_cons, List.length_nil, flat]
  omega

theorem network_length_pairs (n : Nat) :
    (network (disjointPairs n)).length = 3 * n + 2 := by
  have count (xs : List (Fin n)) :
      ((xs.map (fun i => [(i, false), (i, true)])).map List.length).sum = 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, ih]
      omega
  rw [network_size]
  unfold disjointPairs
  rw [count, List.length_map, List.length_finRange]
  omega

theorem disjoint_network_explicit_family_lower {n : Nat} {tests : List (Finset (Choice n))}
    (exactOn : ∀ s : Finset (Choice n), ForcesConflict (disjointPairs n) s ↔ ∃ t ∈ tests, t ⊆ s) :
    2 ^ n ≤ tests.length :=
  explicit_family_lower (fun s => (forcesConflict_iff_covers ..).symm.trans (exactOn s))

end CanonicalResidual.GuardSupport

#print axioms CanonicalResidual.GuardSupport.forcesConflict_iff_covers
