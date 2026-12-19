import ResidualAffineBoundarySyndromeGuardPathChoicePairProjection

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Endpoint allowed allowed_exact)
open ChoicePairProjection (Task Frame Joint supports)

set_option maxHeartbeats 1520000
set_option maxRecDepth 4300

abbrev Mask := List Endpoint

def coexist (s : Board) (a b : Endpoint) : Bool :=
  ((a.1 != b.1) || (a.2 == b.2)) && allowed s a b

theorem coexist_exact {s : Board} {a b : Endpoint} :
    coexist s a b = true ↔ (a.1 ≠ b.1 ∨ a.2 = b.2) ∧ allowed s a b = true := by simp [coexist]

theorem coexist_symm {s : Board} {a b : Endpoint} (h : coexist s a b = true) :
    coexist s b a = true := by
  obtain ⟨distinct,edge⟩ := coexist_exact.mp h
  refine coexist_exact.mpr ⟨distinct.elim (Or.inl ∘ Ne.symm) (Or.inr ∘ Eq.symm),?_⟩
  exact (allowed_exact ..).mpr (And.symm ((allowed_exact ..).mp edge))

def coherent (s : Board) (picked : List Endpoint) : Prop :=
  ∀ a ∈ picked,∀ b ∈ picked,coexist s a b = true

def blocked (masks : List Mask) (picked : List Endpoint) : Prop :=
  ∀ m ∈ masks,∃ e ∈ picked,e ∉ m

def Obstruction (s : Board) (masks : List Mask) (pool : List Endpoint) : Prop :=
  ∃ picked : List Endpoint, picked ⊆ pool ∧ coherent s picked ∧ blocked masks picked

def blockers (s : Board) (m : Mask) (pool : List Endpoint) : List Endpoint :=
  pool.filter fun e => !m.contains e && coexist s e e

def retained (e : Endpoint) (masks : List Mask) : List Mask :=
  masks.filter (·.contains e)

def compatiblePool (s : Board) (e : Endpoint) (pool : List Endpoint) : List Endpoint :=
  pool.filter (coexist s e)

def hunt (s : Board) : Nat → List Mask → List Endpoint → Bool
  | 0, masks, _ => masks.isEmpty
  | cap+1, masks, pool =>
    match masks with
    | [] => true
    | first :: rest => (blockers s first pool).any fun e =>
      hunt s cap (retained e (first :: rest)) (compatiblePool s e pool)

private theorem coherent_subset {s : Board} {inner outer : List Endpoint} (sub : inner ⊆ outer)
    (ok : coherent s outer) : coherent s inner := fun x hx y hy => ok x (sub hx) y (sub hy)

private theorem coherent_prepend {s : Board} {picked : List Endpoint} {e : Endpoint}
    (prior : coherent s picked) (self : coexist s e e = true)
    (cross : ∀ f ∈ picked,coexist s e f = true) : coherent s (e :: picked) := by
  intro u hu v hv
  rcases List.mem_cons.mp hu with one | past
  · subst u
    rcases List.mem_cons.mp hv with one | past
    · subst v
      exact self
    · exact cross v past
  · rcases List.mem_cons.mp hv with one | later
    · subst v
      exact coexist_symm (cross u past)
    · exact prior u past v later

private theorem blockers_exact {s : Board} {m : Mask} {pool : List Endpoint} {e : Endpoint} :
    e ∈ blockers s m pool ↔ e ∈ pool ∧ e ∉ m ∧ coexist s e e = true := by simp [blockers]

private theorem retained_decreases {first : Mask} {tail : List Mask} {e : Endpoint} (block : e ∉ first) :
    (retained e (first :: tail)).length < (first :: tail).length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨first,List.mem_cons_self,by simp [block]⟩

theorem hunt_sound_bounded {s : Board} (cap : Nat) {masks : List Mask} {pool : List Endpoint}
    (hit : hunt s cap masks pool = true) :
    ∃ picked : List Endpoint, picked ⊆ pool ∧ coherent s picked ∧ blocked masks picked ∧
      picked.length ≤ cap := by
  induction cap generalizing masks pool with
  | zero =>
    have nil : masks = [] := List.isEmpty_iff.mp hit
    exact ⟨[],by simp,by simp [coherent],by simp [blocked,nil],by simp⟩
  | succ n ih =>
    cases masks with
    | nil => exact ⟨[],by simp,by simp [coherent],by simp [blocked],by simp⟩
    | cons first tail =>
      obtain ⟨e,listed,more⟩ := List.any_eq_true.mp hit
      obtain ⟨atPool,_,self⟩ := blockers_exact.mp listed
      obtain ⟨picked,sub,joins,covers,small⟩ := ih more
      refine ⟨e :: picked,?_,coherent_prepend joins self (fun f hf => (List.mem_filter.mp (sub hf)).2),?_,
        Nat.succ_le_succ small⟩
      · intro f hf
        rcases List.mem_cons.mp hf with eq | past
        · exact eq.symm ▸ atPool
        · exact (List.mem_filter.mp (sub past)).1
      · intro m hm
        by_cases old : e ∈ m
        · have inPass : m ∈ retained e (first :: tail) := List.mem_filter.mpr ⟨hm,List.contains_iff_mem.mpr old⟩
          obtain ⟨f,hf,miss⟩ := covers m inPass
          exact ⟨f,List.mem_cons_of_mem _ hf,miss⟩
        · exact ⟨e,List.mem_cons_self,old⟩

theorem hunt_sound {s : Board} (cap : Nat) {masks : List Mask} {pool : List Endpoint}
    (hit : hunt s cap masks pool = true) : Obstruction s masks pool := by
  obtain ⟨picked,sub,joins,covers,_⟩ := hunt_sound_bounded cap hit
  exact ⟨picked,sub,joins,covers⟩

theorem hunt_complete {s : Board} {cap : Nat} {masks : List Mask} {pool : List Endpoint}
    (budget : masks.length ≤ cap) (bad : Obstruction s masks pool) : hunt s cap masks pool = true := by
  induction cap generalizing masks pool with
  | zero =>
    have nil : masks = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp budget)
    simp [nil,hunt]
  | succ n ih =>
    cases masks with
    | nil => rfl
    | cons first tail =>
      obtain ⟨picked,sub,joins,covers⟩ := bad
      obtain ⟨e,he,failed⟩ := covers first List.mem_cons_self
      apply List.any_eq_true.mpr
      refine ⟨e,blockers_exact.mpr ⟨sub he,failed,joins e he e he⟩,?_⟩
      have decreases := retained_decreases (tail := tail) failed
      apply ih (by omega)
      refine ⟨picked,fun f hf => List.mem_filter.mpr ⟨sub hf,joins e he f hf⟩,joins,?_⟩
      exact fun m hm => covers m (List.mem_filter.mp hm).1

theorem hunt_exact {s : Board} {cap : Nat} {masks : List Mask} {pool : List Endpoint}
    (budget : masks.length ≤ cap) :
    hunt s cap masks pool = true ↔ Obstruction s masks pool :=
  ⟨hunt_sound cap,hunt_complete budget⟩

private theorem blockers_short {masks : List Mask} {picked : List Endpoint} (bad : blocked masks picked) :
    ∃ fewer : List Endpoint, fewer ⊆ picked ∧ fewer.length ≤ masks.length ∧ blocked masks fewer := by
  induction masks with
  | nil => exact ⟨[],by simp,by simp,by simp [blocked]⟩
  | cons first tail ih =>
    obtain ⟨e,he,blockedFirst⟩ := bad first List.mem_cons_self
    obtain ⟨rest,sub,size,blockedRest⟩ := ih (fun m hm => bad m (List.mem_cons_of_mem _ hm))
    refine ⟨e :: rest,?_,Nat.succ_le_succ size,?_⟩
    · intro f hf
      exact (List.mem_cons.mp hf).elim (fun eq => eq.symm ▸ he) (fun used => sub used)
    · intro m hm
      rcases List.mem_cons.mp hm with eq | old
      · exact ⟨e,List.mem_cons_self,eq.symm ▸ blockedFirst⟩
      · obtain ⟨f,hf,miss⟩ := blockedRest m old
        exact ⟨f,List.mem_cons_of_mem _ hf,miss⟩

theorem obstruction_small {s : Board} {masks : List Mask} {pool : List Endpoint}
    (bad : Obstruction s masks pool) :
    ∃ picked : List Endpoint, picked ⊆ pool ∧ coherent s picked ∧ blocked masks picked ∧
      picked.length ≤ masks.length := by
  obtain ⟨picked,sub,ok,blocked⟩ := bad
  obtain ⟨fewer,inside,cap,miss⟩ := blockers_short blocked
  exact ⟨fewer,fun _ h => sub (inside h),coherent_subset inside ok,miss,cap⟩

def mask (t : Task) (pool : List Endpoint) (j : Joint) : Mask := pool.filter (supports t j)

def masks (t : Task) (pool : List Endpoint) (live : List Joint) : List Mask :=
  (live.map (mask t pool)).dedup

theorem masks_count (t : Task) (pool : List Endpoint) (live : List Joint) :
    (masks t pool live).length ≤ live.length :=
  (List.dedup_sublist _).length_le.trans (by simp)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent
