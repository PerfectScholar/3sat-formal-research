import ResidualColourPaletteBoundaryGateWitnessGeneratedNative

/-! Saturate the width-three intermediate vocabulary while retaining the
input as a fixed prefix. Ordered words over the original alphabet bound the
search, but the implementation never enumerates that bounding vocabulary. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1850000

abbrev Query := Oracle × CNF Nat
abbrev State := CNF Nat × Bool

def words (alphabet : Clause Nat) : Nat → CNF Nat
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun l => (words alphabet k).map (l :: ·)

def pool (alphabet : Clause Nat) : CNF Nat :=
  words alphabet 0 ++ words alphabet 1 ++ words alphabet 2 ++ words alphabet 3

def fuel (rs : CNF Nat) : Nat :=
  let n := rs.flatten.length
  1 + n + n*n + n*n*n

def fresh (q : Query × CNF Nat) : CNF Nat :=
  let known := q.1.2 ++ q.2
  (learn (q.1.1,known)).filter fun r => !known.contains r

def step (q : Query) (rs : CNF Nat) : CNF Nat := rs ++ fresh (q,rs)

def tick (q : Query) (s : State) : State :=
  if s.2 then s else
    let more := fresh (q,s.1)
    (s.1 ++ more,more.isEmpty)

def close (q : Query) : CNF Nat := ((tick q)^[fuel q.2] ([],false)).1

def closedCatalog (q : Query) : CNF Nat := q.2 ++ close q

def Fixed (q : Query) (rs : CNF Nat) : Prop :=
  learn (q.1,q.2 ++ rs) ⊆ q.2 ++ rs

def Bounded (q : Query) (rs : CNF Nat) : Prop :=
  rs.Nodup ∧ rs ⊆ pool q.2.flatten

theorem words_mem {alphabet r : Clause Nat} {k : Nat} :
    r ∈ words alphabet k ↔ r.length = k ∧ r ⊆ alphabet := by
  induction k generalizing r with
  | zero => cases r <;> simp [words,List.nil_subset]
  | succ k ih =>
    constructor
    · intro found
      obtain ⟨l,hl,inside⟩ := List.mem_flatMap.mp found
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp inside
      obtain ⟨len,sub⟩ := ih.mp ht
      exact ⟨by simp [len],List.cons_subset.mpr ⟨hl,sub⟩⟩
    · rintro ⟨len,sub⟩
      rcases r with _ | ⟨l,t⟩
      · simp at len
      · obtain ⟨hl,ht⟩ := List.cons_subset.mp sub
        exact List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem (ih.mpr ⟨Nat.succ.inj len,ht⟩)⟩

private theorem flatMap_length {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (same : ∀ x, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons,same,ih,Nat.succ_mul,Nat.add_comm]

theorem words_length (alphabet : Clause Nat) (k : Nat) :
    (words alphabet k).length = alphabet.length ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,flatMap_length alphabet (fun l => (words alphabet k).map (l :: ·))
      (words alphabet k).length (fun _ => List.length_map _),ih,pow_succ,Nat.mul_comm]

theorem pool_mem {alphabet r : Clause Nat} :
    r ∈ pool alphabet ↔ r.length ≤ 3 ∧ r ⊆ alphabet := by
  simp only [pool,List.mem_append,words_mem]
  constructor
  · rintro (((h | h) | h) | h) <;> exact ⟨by omega,h.2⟩
  · rintro ⟨h,sub⟩
    have sizes : r.length = 0 ∨ r.length = 1 ∨ r.length = 2 ∨ r.length = 3 := by omega
    rcases sizes with l | l | l | l
    · exact .inl (.inl (.inl ⟨l,sub⟩))
    · exact .inl (.inl (.inr ⟨l,sub⟩))
    · exact .inl (.inr ⟨l,sub⟩)
    · exact .inr ⟨l,sub⟩

theorem fuel_exact (rs : CNF Nat) : (pool rs.flatten).length = fuel rs := by
  simp [pool,words_length,fuel,pow_succ,Nat.add_assoc]

theorem learned_alphabet {q : Query} {r : Clause Nat} (seen : r ∈ learn q) : r ⊆ q.2.flatten := by
  obtain ⟨u,hu,v,hv,l,hl,m,hm,edge,width,rfl⟩ := learn_iff.mp seen
  intro p hp
  rcases mem_resolvent.mp hp with ⟨lp,_⟩ | ⟨rp,_⟩
  · exact List.mem_flatten.mpr ⟨u,hu,lp⟩
  · exact List.mem_flatten.mpr ⟨v,hv,rp⟩

theorem learn_mono (o : Oracle) {rs ts : CNF Nat} (sub : rs ⊆ ts) : learn (o,rs) ⊆ learn (o,ts) := by
  intro r hr
  obtain ⟨u,hu,v,hv,l,hl,m,hm,edge,width,same⟩ := learn_iff.mp hr
  exact learn_iff.mpr ⟨u,sub hu,v,sub hv,l,hl,m,hm,edge,width,same⟩

theorem fresh_mem {q : Query} {rs : CNF Nat} {r : Clause Nat} :
    r ∈ fresh (q,rs) ↔ r ∈ learn (q.1,q.2 ++ rs) ∧ r ∉ q.2 ++ rs := by
  simp [fresh]

theorem learn_next (q : Query) (rs : CNF Nat) : learn (q.1,q.2 ++ rs) ⊆ q.2 ++ step q rs := by
  intro r hr
  by_cases present : r ∈ q.2 ++ rs
  · rcases List.mem_append.mp present with original | previous
    · exact List.mem_append_left _ original
    · exact List.mem_append_right _ (List.mem_append_left _ previous)
  · exact List.mem_append_right _ (List.mem_append_right _ (fresh_mem.mpr ⟨hr,present⟩))

theorem step_sublist (q : Query) (rs : CNF Nat) : rs.Sublist (step q rs) :=
  List.sublist_append_left _ _

theorem step_fixed_iff (q : Query) (rs : CNF Nat) : step q rs = rs ↔ Fixed q rs := by
  constructor
  · intro same r learnable
    by_contra notSeen
    have new : r ∈ fresh (q,rs) := fresh_mem.mpr ⟨learnable,notSeen⟩
    have included : r ∈ step q rs := List.mem_append_right _ new
    exact notSeen (List.mem_append_right _ (same ▸ included))
  · intro fixed
    have empty : fresh (q,rs) = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr =>
      (fresh_mem.mp hr).2 (fixed ((fresh_mem.mp hr).1))
    simp [step,empty]

theorem step_strict {q : Query} {rs : CNF Nat} (moved : step q rs ≠ rs) :
    rs.length < (step q rs).length := by
  have sub := step_sublist q rs
  exact lt_of_le_of_ne sub.length_le (fun same => moved (sub.eq_of_length same).symm)

theorem step_bounded {q : Query} {rs : CNF Nat} (bounded : Bounded q rs) : Bounded q (step q rs) := by
  have newUnique : (fresh (q,rs)).Nodup := (List.nodup_dedup _).sublist List.filter_sublist
  refine ⟨List.nodup_append.mpr ⟨bounded.1,newUnique,?_⟩,?_⟩
  · intro r before d after same
    subst d
    exact (fresh_mem.mp after).2 (List.mem_append_right _ before)
  · intro r entry
    rcases List.mem_append.mp entry with old | freshRow
    · exact bounded.2 old
    · have produced := (fresh_mem.mp freshRow).1
      refine pool_mem.mpr ⟨learn_width produced,?_⟩
      intro l inR
      obtain ⟨row,origin,hl⟩ := List.mem_flatten.mp (learned_alphabet produced inR)
      rcases List.mem_append.mp origin with seed | derived
      · exact List.mem_flatten.mpr ⟨row,seed,hl⟩
      · exact (pool_mem.mp (bounded.2 derived)).2 hl

theorem step_entailed {b seed rs : CNF Nat} (thin : Binary b) {a : Nat → Bool}
    (base : b.eval a = true) (original : seed.eval a = true) (current : rs.eval a = true) :
    (step (build b,seed) rs).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with prior | next
  · exact (CNF.eval_eq_true_iff ..).mp current r prior
  · exact learn_entailed thin (fresh_mem.mp next).1 a (by simp [CNF.eval_append,base,original,current])

theorem rounds_fixed {q : Query} {rs : CNF Nat} (bounded : Bounded q rs) (i : Nat)
    (enough : fuel q.2 ≤ rs.length + i) : Fixed q ((step q)^[i] rs) := by
  induction i generalizing rs with
  | zero =>
    apply (step_fixed_iff q rs).mp
    by_contra moved
    have inc := step_strict moved
    have limit := ((step_bounded bounded).1.length_le_of_subset (step_bounded bounded).2)
    rw [fuel_exact] at limit
    omega
  | succ i ih =>
    by_cases same : step q rs = rs
    · rw [Function.iterate_fixed same]
      exact (step_fixed_iff _ _).mp same
    · rw [Function.iterate_succ_apply]
      have inc := step_strict same
      exact ih (step_bounded bounded) (by omega)

theorem tick_sound (q : Query) (s : State) (stop : s.2 = true → Fixed q s.1) :
    (tick q s).1 = step q s.1 ∧ ((tick q s).2 = true → Fixed q (tick q s).1) := by
  obtain ⟨rs,flag⟩ := s
  cases flag with
  | true => exact ⟨((step_fixed_iff q rs).mpr (stop rfl)).symm,stop⟩
  | false =>
    constructor
    · rfl
    · intro done
      have none : fresh (q,rs) = [] := List.isEmpty_iff.mp done
      have same : step q rs = rs := by simp [step,none]
      change Fixed q (step q rs)
      rw [same]
      exact (step_fixed_iff q rs).mp same

theorem tick_rounds (q : Query) (i : Nat) :
    ((tick q)^[i] ([],false)).1 = (step q)^[i] [] ∧
    (((tick q)^[i] ([],false)).2 = true → Fixed q ((tick q)^[i] ([],false)).1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨next,valid⟩ := tick_sound q _ ih.2
    exact ⟨next.trans (congrArg (step q) ih.1),valid⟩

theorem rounds_sublist (q : Query) (i j : Nat) (later : i ≤ j) :
    ((step q)^[i] []).Sublist ((step q)^[j] []) := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le later
  rw [Nat.add_comm i extra,Function.iterate_add_apply]
  clear later
  generalize ((step q)^[i] ([] : CNF Nat)) = seed
  induction extra with
  | zero => exact List.Sublist.refl _
  | succ extra ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step_sublist _ _)

theorem close_fixed (q : Query) : Fixed q (close q) := by
  rw [close,(tick_rounds q _).1]
  exact rounds_fixed ⟨List.nodup_nil,List.nil_subset _⟩ _ (by simp)

theorem rounds_bounded (q : Query) (i : Nat) : Bounded q ((step q)^[i] []) := by
  induction i with
  | zero => exact ⟨List.nodup_nil,List.nil_subset _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact step_bounded ih

theorem close_bounded (q : Query) : Bounded q (close q) := by
  rw [close,(tick_rounds q _).1]
  exact rounds_bounded _ _

theorem close_count (q : Query) : (close q).length ≤ fuel q.2 := by
  have bounded := close_bounded q
  exact (bounded.1.length_le_of_subset bounded.2).trans_eq (fuel_exact q.2)

theorem closedCatalog_least (q : Query) (candidate : CNF Nat) (seed : q.2 ⊆ candidate)
    (fixed : learn (q.1,candidate) ⊆ candidate) : closedCatalog q ⊆ candidate := by
  have visits (i : Nat) : q.2 ++ (step q)^[i] [] ⊆ candidate := by
    induction i with
    | zero => simpa using seed
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      rcases List.mem_append.mp hr with original | derived
      · exact seed original
      · rcases List.mem_append.mp derived with before | latest
        · exact ih (List.mem_append_right _ before)
        · exact fixed (learn_mono q.1 ih (fresh_mem.mp latest).1)
  simpa only [closedCatalog,close,(tick_rounds q _).1] using visits (fuel q.2)

theorem close_entailed {b seed : CNF Nat} (thin : Binary b) {a : Nat → Bool}
    (base : b.eval a = true) (original : seed.eval a = true) :
    (close (build b,seed)).eval a = true := by
  have all (i : Nat) : ((step (build b,seed))^[i] []).eval a = true := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact step_entailed thin base original ih
  simpa only [close,(tick_rounds _ _).1] using all (fuel seed)

theorem close_false {q : Query} {a : Nat → Bool}
    (seed : ∀ r ∈ q.2,r.eval a = false) {r : Clause Nat} (used : r ∈ close q) :
    r.eval a = false := by
  have seen (i : Nat) : ∀ r ∈ (step q)^[i] [],r.eval a = false := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      rcases List.mem_append.mp hr with old | new
      · exact ih r old
      · apply learn_false (p := (q.1,q.2 ++ (step q)^[i] [])) _ (fresh_mem.mp new).1
        intro d hd
        rcases List.mem_append.mp hd with original | prior
        · exact seed d original
        · exact ih d prior
  exact seen _ r (by simpa only [close,(tick_rounds q _).1] using used)

theorem closedCatalog_false {q : Query} {a : Nat → Bool}
    (seed : ∀ r ∈ q.2,r.eval a = false) {r : Clause Nat} (used : r ∈ closedCatalog q) :
    r.eval a = false := by
  rcases List.mem_append.mp used with original | learned
  · exact seed r original
  · exact close_false seed learned

theorem closedCatalog_prefix (q : Query) : q.2.zipIdx ⊆ (closedCatalog q).zipIdx := by
  intro r hr
  unfold closedCatalog
  rw [List.zipIdx_append]
  exact List.mem_append_left _ hr

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation