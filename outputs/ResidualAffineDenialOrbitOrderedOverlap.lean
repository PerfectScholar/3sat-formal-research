
import ResidualAffineDenialOrbitTwoKernels

/-! Exact ordered-union certificates using only singleton and pair intersection counts. -/

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap

abbrev Matrix := Nat × (List Nat × List (List Nat))

def loss (m : Matrix) (i : Nat) : Nat := m.2.1.getD i 0

def pair (m : Matrix) (j i : Nat) : Nat := (m.2.2.getD j []).getD i 0

def neighbours (m : Matrix) (j : Nat) : List Nat :=
  (List.range j).filter fun i => 0 < pair m j i

def separated (m : Matrix) (xs : List Nat) : Bool :=
  xs.all fun i => xs.all fun k => !(i < k && 0 < pair m k i)

def credit (m : Matrix) (j : Nat) : Option Nat :=
  let xs := neighbours m j
  if xs.any (fun i => pair m j i == loss m j) then some (loss m j)
  else if separated m xs then some ((xs.map (pair m j)).sum)
  else none

def audit (m : Matrix) : List (Option Nat) :=
  (List.range m.2.1.length).map (credit m)

def tally (m : Matrix) : Option Bool :=
  let bs := audit m
  if bs.all Option.isSome then
    some (m.2.1.sum < m.1 + (bs.map fun x => x.getD 0).sum)
  else none

def remainingMass (m : Matrix) : Option Nat :=
  let bs := audit m
  if bs.all Option.isSome then
    some (m.1 + (bs.map fun x => x.getD 0).sum - m.2.1.sum)
  else none

theorem tally_available {m : Matrix}
    (admit : ∀ j < m.2.1.length,
      (∃ i ∈ neighbours m j, pair m j i = loss m j) ∨
        ∀ i ∈ neighbours m j, ∀ k ∈ neighbours m j, i < k → pair m k i = 0) :
    ∃ out, tally m = some out := by
  have ready : (audit m).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rcases admit j (List.mem_range.mp hj) with ⟨i,hi,hit⟩ | sep
    · have full : (neighbours m j).any (fun i => pair m j i == loss m j) = true :=
        List.any_eq_true.mpr ⟨i,hi,beq_iff_eq.mpr hit⟩
      simp [credit,full]
    · have good : separated m (neighbours m j) = true := by
        apply List.all_eq_true.mpr
        intro i hi
        apply List.all_eq_true.mpr
        intro k hk
        by_cases lt : i < k
        · simp [sep i hi k hk lt]
        · simp [lt]
      by_cases full : (neighbours m j).any (fun i => pair m j i == loss m j) = true <;>
        simp [credit,full,good]
  exact ⟨decide (m.2.1.sum < m.1 + ((audit m).map fun x => x.getD 0).sum),by simp [tally,ready]⟩

section Exact

variable {X : Type} [DecidableEq X]

def union : List Nat → (Nat → Finset X) → Finset X
  | [], _ => ∅
  | i :: is, e => e i ∪ union is e

theorem mem_union {is : List Nat} {e : Nat → Finset X} {x : X} :
    x ∈ union is e ↔ ∃ i ∈ is, x ∈ e i := by
  induction is with
  | nil => simp [union]
  | cons i is ih =>
    simp only [union,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (yes | ⟨k,hk,hit⟩)
      · exact ⟨i,Or.inl rfl,yes⟩
      · exact ⟨k,Or.inr hk,hit⟩
    · rintro ⟨k,rfl | hk,hit⟩
      · exact Or.inl hit
      · exact Or.inr ⟨k,hk,hit⟩

structure Measures (m : Matrix) (d : Nat) (worlds : Finset X) (e : Nat → Finset X) : Prop where
  positive : 0 < d
  capacity : d * worlds.card = m.1 * worlds.card
  subset : ∀ i < m.2.1.length, e i ⊆ worlds
  single : ∀ i < m.2.1.length, d * (e i).card = loss m i * worlds.card
  double : ∀ j < m.2.1.length, ∀ i < j,
    d * (e j ∩ e i).card = pair m j i * worlds.card
  live : 0 < worlds.card

private theorem neighbours_mem {m : Matrix} {j i : Nat} :
    i ∈ neighbours m j ↔ i < j ∧ 0 < pair m j i := by
  simp [neighbours]

private theorem prior_inter {m : Matrix} {d : Nat} {worlds : Finset X} {e : Nat → Finset X}
    (h : Measures m d worlds e) {j : Nat} (hj : j < m.2.1.length) :
    e j ∩ union (List.range j) e = union (neighbours m j) (fun i => e j ∩ e i) := by
  ext w
  simp only [Finset.mem_inter,mem_union,List.mem_range,neighbours_mem]
  constructor
  · rintro ⟨hw, i, hi, hiw⟩
    have nonzero := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, hiw⟩⟩
    have hpos := Nat.mul_pos h.positive nonzero
    rw [h.double j hj i hi] at hpos
    exact ⟨i, ⟨hi, Nat.pos_of_mul_pos_right hpos⟩, hw, hiw⟩
  · rintro ⟨i, ⟨hi,_⟩, hw, hiw⟩
    exact ⟨hw,i,hi,hiw⟩

private theorem separated_disjoint {m : Matrix} {d : Nat} {worlds : Finset X} {e : Nat → Finset X}
    (h : Measures m d worlds e) {j : Nat} (hj : j < m.2.1.length)
    (hs : separated m (neighbours m j) = true)
    {i k : Nat} (hi : i ∈ neighbours m j) (hk : k ∈ neighbours m j) (hne : i ≠ k) :
    Disjoint (e i) (e k) := by
  have small (a b : Nat) (ha : a ∈ neighbours m j) (hb : b ∈ neighbours m j)
      (hab : a < b) : Disjoint (e a) (e b) := by
    have zero := List.all_eq_true.mp (List.all_eq_true.mp hs a ha) b hb
    have pzero : pair m b a = 0 := by simpa [hab, Nat.pos_iff_ne_zero] using zero
    have count := h.double b (lt_trans (neighbours_mem.mp hb).1 hj) a hab
    rw [pzero, Nat.zero_mul] at count
    have ce : (e b ∩ e a).card = 0 := (Nat.mul_eq_zero.mp count).resolve_left (Nat.ne_of_gt h.positive)
    exact (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ce)).symm
  rcases lt_or_gt_of_ne hne with il | kl
  · exact small i k hi hk il
  · exact (small k i hk hi kl).symm

private theorem union_count {d : Nat} {w : Finset X} {f : Nat → Finset X} {b : Nat → Nat}
    (xs : List Nat) (nd : xs.Nodup)
    (sep : ∀ i ∈ xs, ∀ k ∈ xs, i ≠ k → Disjoint (f i) (f k))
    (counts : ∀ i ∈ xs, d * (f i).card = b i * w.card) :
    d * (union xs f).card = (xs.map b).sum * w.card := by
  induction xs with
  | nil => simp [union]
  | cons i is ih =>
    have hnd := List.nodup_cons.mp nd
    have sep' : Disjoint (f i) (union is f) := by
      refine Finset.disjoint_left.mpr ?_
      intro a hai ha
      obtain ⟨k,hk,hak⟩ := mem_union.mp ha
      have ne : i ≠ k := fun eq => hnd.1 (eq ▸ hk)
      exact Finset.disjoint_left.mp (sep i (by simp) k (by simp [hk]) ne) hai hak
    simp only [union,List.map_cons,List.sum_cons,Finset.card_union_of_disjoint sep',Nat.mul_add,Nat.add_mul]
    rw [counts i (by simp)]
    exact congrArg (fun n => b i * w.card + n) (ih hnd.2
      (fun k hk l hl ne => sep k (List.mem_cons_of_mem _ hk) l (List.mem_cons_of_mem _ hl) ne)
      (fun k hk => counts k (List.mem_cons_of_mem _ hk)))

private theorem credit_exact {m : Matrix} {d : Nat} {worlds : Finset X} {e : Nat → Finset X}
    (h : Measures m d worlds e) {j n : Nat} (hj : j < m.2.1.length)
    (ok : credit m j = some n) :
    d * (e j ∩ union (List.range j) e).card = n * worlds.card := by
  classical
  by_cases full : (neighbours m j).any (fun i => pair m j i == loss m j) = true
  · have eqn : loss m j = n := by simpa [credit,full] using ok
    obtain ⟨i,hi,heq⟩ := List.any_eq_true.mp full
    have lower := (neighbours_mem.mp hi).1
    have p : pair m j i = loss m j := beq_iff_eq.mp heq
    have ce : (e j ∩ e i).card = (e j).card := by
      have same := (h.double j hj i lower).trans (p ▸ (h.single j hj).symm)
      exact Nat.eq_of_mul_eq_mul_left h.positive same
    have sub : e j ⊆ e i := by
      have hh := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := e i)) ce.ge
      exact hh ▸ Finset.inter_subset_right
    have past : e j ⊆ union (List.range j) e := fun a ha =>
      mem_union.mpr ⟨i,List.mem_range.mpr lower,sub ha⟩
    rw [Finset.inter_eq_left.mpr past, h.single j hj, eqn]
  · by_cases sep : separated m (neighbours m j) = true
    · have eqn : ((neighbours m j).map (pair m j)).sum = n := by
        simpa [credit,full,sep] using ok
      rw [prior_inter h hj, ← eqn]
      apply union_count
      · exact (List.nodup_range).filter _
      · intro i hi k hk hne
        apply Finset.disjoint_left.mpr
        intro w hiw hkw
        exact Finset.disjoint_left.mp (separated_disjoint h hj sep hi hk hne)
          (Finset.mem_inter.mp hiw).2 (Finset.mem_inter.mp hkw).2
      · exact fun i hi => h.double j hj i (neighbours_mem.mp hi).1
    · simp [credit,full,sep] at ok

private theorem prefix_count {m : Matrix} {d : Nat} {worlds : Finset X} {e : Nat → Finset X}
    (h : Measures m d worlds e) {n : Nat} (hn : n ≤ m.2.1.length)
    (ok : ∀ i < n, (credit m i).isSome = true) :
    d * (union (List.range n) e).card +
        (((List.range n).map fun i => (credit m i).getD 0).sum) * worlds.card =
      (((List.range n).map (loss m)).sum) * worlds.card := by
  induction n with
  | zero => simp [union]
  | succ j ih =>
    have prev := ih (by omega) (fun i hi => ok i (by omega))
    have size : j < m.2.1.length := by omega
    cases res : credit m j with
    | none => have bad := ok j (by omega); simp [res] at bad
    | some v =>
      have pairCount := credit_exact h size res
      have uappend : ∀ (is : List Nat), union (is ++ [j]) e = e j ∪ union is e := by
        intro is
        induction is with
        | nil => simp [union]
        | cons i is hh => simp [union,hh,Finset.union_left_comm]
      have incl := Finset.card_union_add_card_inter (s := e j) (t := union (List.range j) e)
      have mass := congrArg (d * ·) incl
      simp only [Nat.mul_add] at mass
      rw [h.single j size, pairCount] at mass
      rw [List.range_succ,uappend]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,Nat.add_zero,res,Option.getD_some,Nat.add_mul]
      omega

private theorem audit_count {m : Matrix} {d : Nat} {worlds : Finset X} {e : Nat → Finset X}
    (h : Measures m d worlds e) (granted : (audit m).all Option.isSome = true) :
    d * (union (List.range m.2.1.length) e).card +
      ((audit m).map fun x => x.getD 0).sum * worlds.card = m.2.1.sum * worlds.card := by
  have available : ∀ i < m.2.1.length, (credit m i).isSome = true := fun i hi =>
    List.all_eq_true.mp granted _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have counted := prefix_count h (n := m.2.1.length) le_rfl available
  have rows : (List.range m.2.1.length).map (loss m) = m.2.1 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [loss,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : i < m.2.1.length)]
  rw [rows] at counted
  have auditSum : ((audit m).map fun x => x.getD 0).sum =
      ((List.range m.2.1.length).map fun i => (credit m i).getD 0).sum := by
    simp [audit,List.map_map,Function.comp_def]
  rwa [auditSum]

theorem remainingMass_exact {m : Matrix} {d : Nat} {w : Finset X} {e : Nat → Finset X}
    (h : Measures m d w e) {n : Nat} (ok : remainingMass m = some n) :
    n * w.card = d * (w \ union (List.range m.2.1.length) e).card := by
  by_cases grant : (audit m).all Option.isSome = true
  · have mass : m.1 + ((audit m).map fun x => x.getD 0).sum - m.2.1.sum = n := by
      simpa [remainingMass,grant] using ok
    have inside : union (List.range m.2.1.length) e ⊆ w := by
      intro a ha
      obtain ⟨i,hi,hit⟩ := mem_union.mp ha
      exact h.subset i (List.mem_range.mp hi) hit
    rw [← mass,Nat.sub_mul,Nat.add_mul,← audit_count h grant,← h.capacity,
      Nat.add_sub_add_right,Finset.card_sdiff_of_subset inside,Nat.mul_sub]
  · simp [remainingMass,grant] at ok

theorem tally_exact {m : Matrix} {d : Nat} {worlds : Finset X} {e : Nat → Finset X}
    (h : Measures m d worlds e) {out : Bool} (ok : tally m = some out) :
    out = true ↔ ∃ x ∈ worlds, ∀ i < m.2.1.length, x ∉ e i := by
  classical
  by_cases granted : (audit m).all Option.isSome = true
  · have counted := audit_count h granted
    have cmp : (m.2.1.sum < m.1 + ((audit m).map fun x => x.getD 0).sum) ↔
        (union (List.range m.2.1.length) e).card < worlds.card := by
      rw [← Nat.mul_lt_mul_right h.live, Nat.add_mul,← counted,← h.capacity]
      rw [Nat.add_lt_add_iff_right, Nat.mul_lt_mul_left h.positive]
    have eo : out = decide (m.2.1.sum < m.1 + ((audit m).map fun x => x.getD 0).sum) := by
      simpa [tally,granted,eq_comm] using ok
    rw [eo,decide_eq_true_eq,cmp]
    have sub : union (List.range m.2.1.length) e ⊆ worlds := by
      intro w hw
      obtain ⟨i,hi,hw⟩ := mem_union.mp hw
      exact h.subset i (List.mem_range.mp hi) hw
    constructor
    · intro fewer
      by_contra fail
      push Not at fail
      have back : worlds ⊆ union (List.range m.2.1.length) e := by
        intro w hw
        obtain ⟨i,hi,hw'⟩ := fail w hw
        exact mem_union.mpr ⟨i,List.mem_range.mpr hi,hw'⟩
      exact (Nat.not_lt_of_ge (Finset.card_le_card back)) fewer
    · rintro ⟨x,hx,outside⟩
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
      intro eq
      obtain ⟨i,hi,hit⟩ := mem_union.mp (eq.symm ▸ hx)
      exact outside i (List.mem_range.mp hi) hit
  · simp [tally,granted] at ok

end Exact

#print axioms tally_available
#print axioms tally_exact
#print axioms remainingMass_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap
