import CanonicalResidualSearch
import SharedResidualTrace

/-! A family where each early polarity leaves a separate surviving clause. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset AmortizedBitSearch SharedResidualSearch

namespace Boundary

private def a (n : Nat) := 3*n
private def b (n : Nat) := 3*n+1
private def c (n : Nat) := 3*n+2

private def port (n i : Nat) (phase : Bool) := n + 2*i + if phase then 1 else 0

private theorem port_bounds {n i : Nat} (used : i < n) (t : Bool) :
    n ≤ port n i t ∧ port n i t < a n := by
  cases t <;> simp [port, a] <;> omega

private theorem port_inj {n i j : Nat} {s t : Bool} (same : port n i s = port n j t) :
    i = j ∧ s = t := by
  cases s <;> cases t <;> simp [port] at same ⊢ <;> omega

private def tag (n i : Nat) (s : Bool) : Row := {(port n i s, true), (a n, true)}
private def gate (n i : Nat) (s : Bool) : Row := insert (i, !s) (tag n i s)
private def link (n i : Nat) : Row := {(port n i false, false), (port n i true, false), (b n, true)}
private def coreRow (n : Nat) (s t u : Bool) : Row := {(a n, s), (b n, t), (c n, u)}

private def core (n : Nat) : Key :=
  (Finset.univ : Finset (Bool × Bool × Bool)).image fun p => coreRow n p.1 p.2.1 p.2.2

private theorem mem_core {n : Nat} {r : Row} :
    r ∈ core n ↔ ∃ s t u : Bool, r = coreRow n s t u := by
  simp only [core, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s,t,u⟩, eq⟩
    exact ⟨s,t,u,eq.symm⟩
  · rintro ⟨s,t,u,rfl⟩
    exact ⟨(s,t,u),rfl⟩

private theorem tag_card {n i : Nat} (used : i < n) (s : Bool) : (tag n i s).card = 2 := by
  have different : port n i s ≠ a n := by have := (port_bounds used s).2; omega
  simp [tag, different]

private theorem tag_inj {n i j : Nat} {s t : Bool} (used : i < n)
    (eq : tag n i s = tag n j t) : i = j ∧ s = t := by
  have has : (port n i s, true) ∈ tag n j t := eq ▸ (Finset.mem_insert_self ..)
  simp only [tag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at has
  exact port_inj (has.resolve_right (by have := (port_bounds used s).2; omega))

private theorem gate_card {n i : Nat} (used : i < n) (s : Bool) : (gate n i s).card = 3 := by
  have near : i ≠ port n i s := by have := (port_bounds used s).1; omega
  have far : i ≠ a n := by unfold a; omega
  have fresh : (i, !s) ∉ tag n i s := by simp [tag, near, far]
  simp only [gate, Finset.card_insert_of_notMem fresh, tag_card used s, Nat.reduceAdd]

private theorem link_card {n i : Nat} (used : i < n) : (link n i).card = 3 := by
  have separate : port n i false ≠ port n i true := fun h => Bool.false_ne_true (port_inj h).2
  have second : port n i true ≠ b n := by
    have := (port_bounds used true).2
    unfold a at this
    unfold b
    omega
  simp [link, separate, second]

private theorem core_card (n : Nat) (s t u : Bool) : (coreRow n s t u).card = 3 := by
  have ab : a n ≠ b n := by unfold a b; omega
  have ac : a n ≠ c n := by unfold a c; omega
  have bc : b n ≠ c n := by unfold b c; omega
  simp [coreRow, ab, ac, bc]

private inductive InputRow (n k : Nat) (bits : Nat → Bool) : Row → Prop
  | core (s t u : Bool) : InputRow n k bits (coreRow n s t u)
  | link (i : Nat) (used : i < n) : InputRow n k bits (link n i)
  | flag (i : Nat) (used : i < n) (past : i < k) : InputRow n k bits (tag n i (bits i))
  | gate (i : Nat) (used : i < n) (future : k ≤ i) (s : Bool) : InputRow n k bits (gate n i s)

private def localRows (n k : Nat) (bits : Nat → Bool) (i : Nat) : Key :=
  if i < k then {tag n i (bits i)} else {gate n i false, gate n i true}

def state (n k : Nat) (bits : Nat → Bool) : Key :=
  (core n ∪ (Finset.range n).image (link n)) ∪ (Finset.range n).biUnion (localRows n k bits)

private theorem mem_state {n k : Nat} {bits : Nat → Bool} {r : Row} :
    r ∈ state n k bits ↔ InputRow n k bits r := by
  simp only [state, localRows, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, mem_core]
  constructor
  · rintro ((⟨s,t,u,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,member⟩)
    · exact .core s t u
    · exact .link i hi
    · by_cases past : i < k
      · simp only [past, ite_true, Finset.mem_singleton] at member
        exact member.symm ▸ InputRow.flag i hi past
      · simp only [past, ite_false, Finset.mem_insert, Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact .gate i hi (Nat.le_of_not_gt past) false
        · exact .gate i hi (Nat.le_of_not_gt past) true
  · rintro (⟨s,t,u⟩ | ⟨i,hi⟩ | ⟨i,hi,past⟩ | ⟨i,hi,future,s⟩)
    · exact Or.inl (Or.inl ⟨s,t,u,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,hi,rfl⟩)
    · exact Or.inr ⟨i,hi,by simp [past]⟩
    · exact Or.inr ⟨i,hi,by cases s <;> simp [Nat.not_lt_of_ge future]⟩

private theorem rows_large {n k : Nat} {bits : Nat → Bool} {r : Row} (mem : r ∈ state n k bits) :
    2 ≤ r.card := by
  rcases mem_state.mp mem with ⟨s,t,u⟩ | ⟨i,hi⟩ | ⟨i,hi,_⟩ | ⟨i,hi,_,s⟩
  · simp [core_card]
  · simp [link_card hi]
  · simp [tag_card hi]
  · simp [gate_card hi]

private theorem tag_in_state {n k i : Nat} {bits : Nat → Bool} {s : Bool} (used : i < n) :
    tag n i s ∈ state n k bits ↔ i < k ∧ s = bits i := by
  constructor
  · intro mem
    generalize eq : tag n i s = row at mem
    cases mem_state.mp mem with
    | core p q r => have card := congrArg Finset.card eq; simp [tag_card used s, core_card] at card
    | link j hj => have card := congrArg Finset.card eq; simp [tag_card used s, link_card hj] at card
    | flag j hj jPast =>
      obtain ⟨name, value⟩ := tag_inj used eq
      subst j
      exact ⟨jPast, value⟩
    | gate j hj jNext t => have card := congrArg Finset.card eq; simp [tag_card used s, gate_card hj t] at card
  · rintro ⟨past, rfl⟩
    exact mem_state.mpr (.flag i used past)

theorem state_rejects (n k : Nat) (bits : Nat → Bool) : ¬ Sat (state n k bits) := by
  rintro ⟨assignment, model⟩
  have row := mem_state.mpr (InputRow.core (n := n) (k := k) (bits := bits)
    (!(assignment (a n))) (!(assignment (b n))) (!(assignment (c n))))
  obtain ⟨l, hl, good⟩ := model _ row
  simp only [coreRow, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · cases h : assignment (a n) <;> simp [h] at good
  · cases h : assignment (b n) <;> simp [h] at good
  · cases h : assignment (c n) <;> simp [h] at good

private theorem tag_var_large {n i : Nat} (hi : i < n) {s : Bool} {lit : Literal Nat}
    (hl : lit ∈ tag n i s) : n ≤ lit.1 := by
  rcases Finset.mem_insert.mp hl with rfl | equal
  · exact (port_bounds hi s).1
  · obtain rfl := Finset.mem_singleton.mp equal
    change n ≤ a n
    unfold a
    omega

private theorem core_var_large {n : Nat} {r : Row} (hr : r ∈ core n) {lit : Literal Nat}
    (hl : lit ∈ r) : n ≤ lit.1 := by
  obtain ⟨s,t,u,rfl⟩ := mem_core.mp hr
  simp only [coreRow, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [a,b,c] <;> omega

private theorem link_var_large {n i : Nat} (used : i < n) {lit : Literal Nat} (hl : lit ∈ link n i) :
    n ≤ lit.1 := by
  simp only [link, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact (port_bounds used false).1
  · exact (port_bounds used true).1
  · simp [b]; omega

private theorem min_var {n k : Nat} {bits : Nat → Bool} (early : k < n) :
    k ∈ vars (state n k bits) ∧ ∀ v ∈ vars (state n k bits), k ≤ v := by
  refine ⟨mem_vars.mpr ⟨gate n k false, mem_state.mpr (.gate k early le_rfl false), true, by simp [gate]⟩, ?_⟩
  intro v hv
  obtain ⟨r, hr, s, use⟩ := mem_vars.mp hv
  cases mem_state.mp hr with
  | core p q t =>
    exact early.le.trans (core_var_large (mem_core.mpr ⟨p,q,t,rfl⟩) use)
  | link i hi => exact early.le.trans (link_var_large hi use)
  | flag i hi past => exact early.le.trans (tag_var_large hi use)
  | gate i hi future t =>
    rcases Finset.mem_insert.mp use with pivot | port
    · exact (Prod.mk.inj pivot).1.symm ▸ future
    · exact early.le.trans (tag_var_large hi port)

private def apart (n k pivot : Nat) (bits : Nat → Bool) : Key :=
  (core n ∪ (Finset.range n).image (link n)) ∪ ((Finset.range n).erase pivot).biUnion (localRows n k bits)

private theorem state_split (n k pivot : Nat) (bits : Nat → Bool) (early : pivot < n) :
    state n k bits = apart n k pivot bits ∪ localRows n k bits pivot := by
  ext row
  simp only [state, apart, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro (base | ⟨i, hi, member⟩)
    · exact Or.inl (Or.inl base)
    · by_cases isPivot : i = pivot
      · subst i
        exact Or.inr member
      · exact Or.inl (Or.inr ⟨i, ⟨isPivot, hi⟩, member⟩)
  · rintro ((base | ⟨i, ⟨_, hi⟩, member⟩) | member)
    · exact Or.inl base
    · exact Or.inr ⟨i, hi, member⟩
    · exact Or.inr ⟨pivot, early, member⟩

private theorem apart_avoids {n k : Nat} {bits : Nat → Bool} (early : k < n) :
    k ∉ vars (apart n k k bits) := by
  rintro hit
  obtain ⟨r, hr, s, lit⟩ := mem_vars.mp hit
  simp only [apart, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_erase,
    Finset.mem_range] at hr
  rcases hr with ((co | ⟨i, hi, rfl⟩) | ⟨i, ⟨different, hi⟩, member⟩)
  · exact (Nat.not_le_of_gt early) (core_var_large co lit)
  · exact (Nat.not_le_of_gt early) (link_var_large hi lit)
  · have live (t : Bool) : (k,s) ∉ tag n i t := fun h =>
      (Nat.not_le_of_gt early) (tag_var_large hi h)
    by_cases past : i < k
    · simp [localRows, past] at member
      subst r
      exact live _ lit
    · simp only [localRows, past, ite_false, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · rcases Finset.mem_insert.mp lit with eq | part
        · exact different (Prod.mk.inj eq).1.symm
        · exact live _ part
      · rcases Finset.mem_insert.mp lit with eq | part
        · exact different (Prod.mk.inj eq).1.symm
        · exact live _ part

private theorem apart_next (n k : Nat) (bits : Nat → Bool) (phase : Bool) :
    apart n (k+1) k (Function.update bits k phase) = apart n k k bits := by
  have owns (i : Nat) (different : i ≠ k) :
      localRows n (k+1) (Function.update bits k phase) i = localRows n k bits i := by
    have small : i < k+1 ↔ i < k := by omega
    simp [localRows, small, Function.update_of_ne different]
  ext row
  simp only [apart, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro (base | ⟨i, hi, member⟩)
    · exact Or.inl base
    · exact Or.inr ⟨i, hi, owns i hi.1 ▸ member⟩
  · rintro (base | ⟨i, hi, member⟩)
    · exact Or.inl base
    · exact Or.inr ⟨i, hi, (owns i hi.1).symm ▸ member⟩

private theorem restrict_pair {n k : Nat} (early : k < n) (phase : Bool) :
    restrict {gate n k false, gate n k true} k phase = {tag n k phase} := by
  have away (t : Bool) {l : Literal Nat} (used : l ∈ tag n k t) : l.1 ≠ k := by
    have := tag_var_large early used
    omega
  have hit (s t : Bool) : (k,s) ∈ gate n k t ↔ s = !t := by
    simp [gate, show (k,s) ∉ tag n k t from fun hx => away t hx rfl]
  have stripped (s : Bool) : (gate n k s).filter (fun l => l.1 ≠ k) = tag n k s := by
    simp [gate, Finset.filter_insert, Finset.filter_true_of_mem (fun _ hl => away s hl)]
  ext row
  simp only [mem_restrict, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl | rfl, absent, eq⟩
    · rw [stripped] at eq
      have : phase = false := by cases phase <;> simp_all
      simpa [this] using eq.symm
    · rw [stripped] at eq
      have : phase = true := by cases phase <;> simp_all
      simpa [this] using eq.symm
  · intro same
    exact ⟨gate n k phase, by cases phase <;> simp, by cases phase <;> simp [hit],
      (stripped phase).trans same.symm⟩

theorem restrict_state {n k : Nat} (early : k < n) (bits : Nat → Bool) (phase : Bool) :
    restrict (state n k bits) k phase = state n (k+1) (Function.update bits k phase) := by
  rw [state_split n k k bits early, restrict_union, restrict_absent _ _ _ (apart_avoids early)]
  rw [state_split n (k+1) k _ early, apart_next]
  have small : k < k+1 := Nat.lt_succ_self k
  simp [localRows, small, restrict_pair early]

private theorem no_cover {n k : Nat} (early : k < n) (bits : Nat → Bool) (s t : Bool) (diff : s ≠ t) :
    ¬ Covers (state n (k+1) (Function.update bits k s)) (state n (k+1) (Function.update bits k t)) := by
  intro cover
  have tagHere : tag n k s ∈ state n (k+1) (Function.update bits k s) :=
    (tag_in_state early).mpr ⟨Nat.lt_succ_self k, by simp⟩
  obtain ⟨d, there, subset⟩ := cover _ tagHere
  have equal : d = tag n k s := Finset.eq_of_subset_of_card_le subset (tag_card early s ▸ rows_large there)
  have sign := ((tag_in_state early).mp (equal ▸ there)).2
  exact diff (by simpa using sign)

theorem step_state {n k : Nat} (early : k < n) (bits : Nat → Bool) :
    step (state n k bits) =
      .branch [state n (k+1) (Function.update bits k false), state n (k+1) (Function.update bits k true)] := by
  let f := state n k bits
  have noEmpty : (∅ : Row) ∉ f := by
    intro yes
    have count := rows_large yes
    simp at count
  have noUnit : ¬ (unitVars f).Nonempty := by
    rintro ⟨v, hv⟩
    obtain ⟨l, used, _⟩ := Finset.mem_image.mp hv
    have count := rows_large (mem_units.mp used : ({l} : Row) ∈ state n k bits)
    simp at count
  obtain ⟨here, least⟩ := min_var (bits := bits) early
  have live : (vars f).Nonempty := ⟨k, here⟩
  have picked : (vars f).min' live = k :=
    le_antisymm (Finset.min'_le _ _ here) (least _ (Finset.min'_mem _ _))
  change step f = _
  simp only [step, noEmpty, ite_false, noUnit, dite_false, live, dite_true, picked]
  change Action.branch (keepBranches (restrict (state n k bits) k false) (restrict (state n k bits) k true)) = _
  rw [restrict_state early bits false, restrict_state early bits true]
  simp [keepBranches, no_cover early bits false true (by decide), no_cover early bits true false (by decide)]

def root (n : Nat) : Key := state n 0 (fun _ => false)

theorem state_reachable (n k : Nat) (cap : k ≤ n) (bits : Nat → Bool) :
    Reached step (root n) (state n k bits) := by
  induction k with
  | zero =>
    have same : state n 0 bits = root n := by
      have rows : localRows n 0 bits = localRows n 0 (fun _ => false) := by
        funext i
        simp [localRows]
      unfold root state
      rw [rows]
    rw [same]
    exact .initial
  | succ k ih =>
    have early : k < n := cap
    have run := step_state early bits
    have unchanged : Function.update bits k (bits k) = bits := by
      funext v
      by_cases eq : v = k
      · subst v
        simp
      · simp [Function.update_of_ne eq]
    have chooses :
        state n (k+1) bits ∈ [state n (k+1) (Function.update bits k false),
          state n (k+1) (Function.update bits k true)] := by
      have target : state n (k+1) (Function.update bits k (bits k)) = state n (k+1) bits := by rw [unchanged]
      rw [← target]
      cases bits k <;> simp
    exact .child (ih early.le) run chooses

private def terminal (n : Nat) (bits : Fin n → Bool) : Key :=
  state n n (fun i => if h : i < n then bits ⟨i,h⟩ else false)

private theorem terminal_injective (n : Nat) : Function.Injective (terminal n) := by
  intro f g same
  funext i
  have has : tag n i.val (f i) ∈ terminal n f := by
    apply (tag_in_state i.isLt).mpr
    exact ⟨i.isLt, by simp [i.isLt]⟩
  have other : tag n i.val (f i) ∈ terminal n g := same ▸ has
  have cutoff := ((tag_in_state i.isLt).mp other).2
  simpa [i.isLt] using cutoff

theorem terminal_keys_lower (n : Nat) :
    2 ^ n ≤ (callTrace step (2 ^ ((vars (root n)).card + 1)) [] [root n]).length := by
  let fuel := 2 ^ ((vars (root n)).card + 1)
  obtain ⟨b, run, h⟩ := solveWithBinaryRank step_certificate step_decreases step_binary (root n)
  have rejecting : b = false := by
    cases b
    · rfl
    · exact (state_rejects n 0 _ (h.mp rfl)).elim
  subst b
  let trace := callTrace step fuel [] [root n]
  let terminalKeys := (Finset.univ : Finset (Fin n → Bool)).image (terminal n)
  have count : terminalKeys.card = 2 ^ n := by
    simp [terminalKeys, Finset.card_image_of_injective _ (terminal_injective n)]
  have all : terminalKeys ⊆ trace.toFinset := by
    intro key found
    obtain ⟨bits, _, eq⟩ := Finset.mem_image.mp found
    subst key
    exact List.mem_toFinset.mpr (reached_mem_rejected run (state_reachable n n le_rfl _))
  rw [← count]
  exact (Finset.card_le_card all).trans trace.toFinset_card_le

private theorem three_not_taut (x y z : Nat) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (s t u : Bool) : ¬ Tautological ({(x,s),(y,t),(z,u)} : Row) := by
  rintro ⟨l, has, opposite⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at has
  rcases has with rfl | rfl | rfl
  · cases s <;> simp [xy, xz] at opposite
  · cases t <;> simp [Ne.symm xy, yz] at opposite
  · cases u <;> simp [Ne.symm xz, Ne.symm yz] at opposite

private theorem root_rows {n : Nat} {r : Row} (mem : r ∈ root n) : r.card = 3 ∧ ¬ Tautological r := by
  rcases mem_state.mp mem with ⟨s,t,u⟩ | ⟨i,hi⟩ | ⟨i,hi,past⟩ | ⟨i,hi,_,s⟩
  · refine ⟨core_card n s t u, three_not_taut _ _ _ ?_ ?_ ?_ s t u⟩ <;>
      simp [a,b,c]
  · refine ⟨link_card hi, three_not_taut _ _ _ ?_ ?_ ?_ false false true⟩
    · exact fun same => Bool.false_ne_true (port_inj same).2
    · have h := (port_bounds hi false).2
      unfold a at h
      unfold b
      omega
    · have h := (port_bounds hi true).2
      unfold a at h
      unfold b
      omega
  · omega
  · refine ⟨gate_card hi s, three_not_taut _ _ _ ?_ ?_ ?_ (!s) true true⟩
    · have h := (port_bounds hi s).1
      omega
    · unfold a
      omega
    · have h := (port_bounds hi s).2
      omega

private theorem root_card_bound (n : Nat) : (root n).card ≤ 3*n+8 := by
  have coreCount : (core n).card ≤ 8 :=
    Finset.card_image_le.trans (by simp)
  have linkCount : ((Finset.range n).image (link n)).card ≤ n :=
    Finset.card_image_le.trans (by simp)
  have localCount :
      ((Finset.range n).biUnion (localRows n 0 (fun _ => false))).card ≤ n*2 := by
    calc
      _ ≤ (Finset.range n).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (by
        intro i _
        have bound := Finset.card_insert_le (gate n i false) ({gate n i true} : Key)
        simpa [localRows] using bound)
      _ = n*2 := by simp
  have total := Finset.card_union_le
    (core n ∪ (Finset.range n).image (link n))
    ((Finset.range n).biUnion (localRows n 0 (fun _ => false)))
  have base := Finset.card_union_le (core n) ((Finset.range n).image (link n))
  change (state n 0 (fun _ => false)).card ≤ _
  unfold state
  omega

private def gateList (n i : Nat) (s : Bool) : Clause Nat :=
  [(i,!s),(port n i s,true),(a n,true)]

private def linkList (n i : Nat) : Clause Nat :=
  [(port n i false,false),(port n i true,false),(b n,true)]

private theorem gateList_toFinset (n i : Nat) (s : Bool) :
    (gateList n i s).toFinset = gate n i s := by simp [gateList,gate,tag]

private theorem linkList_toFinset (n i : Nat) : (linkList n i).toFinset = link n i := by simp [linkList,link]

/-- The same left-to-right block order as the explicit replay. -/
def prefixCNF (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i => [gateList n i false,gateList n i true,linkList n i]

private theorem mem_prefixCNF (n : Nat) (r : Row) :
    (∃ c ∈ prefixCNF n, c.toFinset = r) ↔
      (∃ i < n, r = link n i) ∨ (∃ i < n, ∃ s, r = gate n i s) := by
  simp only [prefixCNF,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,⟨i,hi,one | two | wire⟩,eq⟩
    · subst c; exact Or.inr ⟨i,hi,false,by simpa only [gateList_toFinset] using eq.symm⟩
    · subst c; exact Or.inr ⟨i,hi,true,by simpa only [gateList_toFinset] using eq.symm⟩
    · subst c; exact Or.inl ⟨i,hi,by simpa only [linkList_toFinset] using eq.symm⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,s,rfl⟩)
    · exact ⟨_,⟨i,hi,Or.inr (Or.inr rfl)⟩,linkList_toFinset ..⟩
    · cases s
      · exact ⟨_,⟨i,hi,Or.inl rfl⟩,gateList_toFinset ..⟩
      · exact ⟨_,⟨i,hi,Or.inr (Or.inl rfl)⟩,gateList_toFinset ..⟩

theorem prefixCNF_width (n : Nat) : ∀ c ∈ prefixCNF n, c.length ≤ 3 := by
  intro r hr
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> simp [gateList,linkList]

theorem encode_prefix_core (n : Nat) (tail : CNF Nat)
    (coreRows : ∀ r : Row, (∃ q ∈ tail, q.toFinset = r) ↔
      ∃ s t u : Bool, r = {(3*n,s),(3*n+1,t),(3*n+2,u)}) :
    encode (prefixCNF n ++ tail) = root n := by
  have members (r : Row) : (∃ q ∈ prefixCNF n ++ tail, q.toFinset = r) ↔ r ∈ root n := by
    rw [root, mem_state]
    constructor
    · rintro ⟨q,used,eq⟩
      rcases List.mem_append.mp used with old | boundary
      · rcases (mem_prefixCNF n r).mp ⟨q,old,eq⟩ with ⟨i,hi,rfl⟩ | ⟨i,hi,s,rfl⟩
        · exact .link i hi
        · exact .gate i hi (Nat.zero_le i) s
      · obtain ⟨s,t,u,rfl⟩ := (coreRows r).mp ⟨q,boundary,eq⟩
        exact .core s t u
    · intro row
      have merge : (∃ q ∈ prefixCNF n, q.toFinset = r) ∨ (∃ q ∈ tail, q.toFinset = r) := by
        cases row with
        | core s t u => exact Or.inr ((coreRows _).mpr ⟨s,t,u,rfl⟩)
        | link i hi => exact Or.inl ((mem_prefixCNF n _).mpr (Or.inl ⟨i,hi,rfl⟩))
        | flag i hi past => omega
        | gate i hi _ s => exact Or.inl ((mem_prefixCNF n _).mpr (Or.inr ⟨i,hi,s,rfl⟩))
      rcases merge with ⟨q,used,eq⟩ | ⟨q,used,eq⟩
      · exact ⟨q,List.mem_append_left _ used,eq⟩
      · exact ⟨q,List.mem_append_right _ used,eq⟩
  ext r
  simp only [encode,Finset.mem_filter,Finset.mem_image,List.mem_toFinset,members]
  exact and_iff_left_of_imp (fun h => (root_rows h).2)

private theorem root_names_bound {n : Nat} {row : Row} (mem : row ∈ root n)
    {l : Literal Nat} (hl : l ∈ row) : l.1 ≤ 3*n+2 := by
  rcases mem_state.mp mem with ⟨s,t,u⟩ | ⟨i,hi⟩ | ⟨i,hi,past⟩ | ⟨i,hi,_,s⟩
  · simp only [coreRow, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [a,b,c]
  · simp only [link, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · have h := (port_bounds hi false).2
      simpa [a] using (Nat.le_of_lt h).trans (by unfold a; omega : a n ≤ 3*n+2)
    · have h := (port_bounds hi true).2
      simpa [a] using (Nat.le_of_lt h).trans (by unfold a; omega : a n ≤ 3*n+2)
    · simp [b]
  · omega
  · simp only [gate, tag, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp
      omega
    · have h := (port_bounds hi s).2
      simpa [a] using (Nat.le_of_lt h).trans (by unfold a; omega : a n ≤ 3*n+2)
    · simp [a]

theorem widthThree_inputs_expand (n : Nat) :
    ∃ f : CNF Nat, (∀ row ∈ f, row.length = 3) ∧ f.length ≤ 3*n+8 ∧
      (∀ row ∈ f, ∀ l ∈ row, l.1 ≤ 3*n+2) ∧ ¬ f.Satisfiable ∧
      2 ^ n ≤ (callTrace step (2 ^ ((vars (encode f)).card + 1)) [] [encode f]).length := by
  let f : CNF Nat := (root n).toList.map Finset.toList
  have same : encode f = root n := by
    ext row
    simp only [encode, f, Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_map,
      Finset.mem_toList]
    constructor
    · rintro ⟨⟨l, ⟨r, hr, rfl⟩, eq⟩, _⟩
      rw [Finset.toList_toFinset] at eq
      exact eq ▸ hr
    · intro hr
      exact ⟨⟨row.toList, ⟨row, hr, rfl⟩, Finset.toList_toFinset _⟩, (root_rows hr).2⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro row hr
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hr
    simpa using (root_rows (Finset.mem_toList.mp mem)).1
  · simpa [f] using root_card_bound n
  · intro row hr l used
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hr
    exact root_names_bound (Finset.mem_toList.mp mem) (Finset.mem_toList.mp used)
  · intro model
    exact state_rejects n 0 _ (same ▸ (sat_encode f).mpr model)
  · exact same.symm ▸ terminal_keys_lower n

#print axioms CanonicalResidual.Boundary.restrict_state
#print axioms CanonicalResidual.Boundary.step_state
#print axioms CanonicalResidual.Boundary.terminal_keys_lower
#print axioms CanonicalResidual.Boundary.widthThree_inputs_expand

end Boundary
end CanonicalResidual
