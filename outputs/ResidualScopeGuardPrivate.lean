import ResidualScopeGuardPrivateBinary
import ResidualScopeGuardUnitNative

/-! Eliminate names local to one exterior guard before checking joint constraints. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate

open Cslib.Logic.PL GuardedCoreProjection
open GuardComponents (Block Query splitRows accepts keys keys_iff)
open GuardUnits (group group_spec)

def allKeys (b : Block) : CNF Nat := [] :: keys b

def others (b : Block) (k : Clause Nat) : CNF Nat :=
  (b.filter fun r => r.1 != k).map Prod.snd

def shared (g h : CNF Nat) : List Nat := g.distinctVars.filter h.distinctVars.contains

def boundary (b : Block) (k : Clause Nat) : List Nat := shared (group b k) (others b k)

def pack (b : Block) : Block :=
  (allKeys b).flatMap fun k => (summary (group b k) (boundary b k)).map fun c => (k,c)

def compress (q : Query) : CNF Nat := (pack (splitRows q)).map fun r => r.1 ++ r.2

def narrow (q : Query) : Bool := GuardGroups.guardNarrow ((splitRows q).map Prod.snd)

theorem boundary_mem {b : Block} {k : Clause Nat} {v : Nat} :
    v ∈ boundary b k ↔ v ∈ (group b k).vars ∧ v ∈ (others b k).vars := by
  simp only [boundary,shared,List.mem_filter,List.contains_iff_mem,CNF.mem_distinctVars]

private theorem row_key {b : Block} {r : GuardComponents.Row} (used : r ∈ b) : r.1 ∈ allKeys b := by
  by_cases zero : r.1 = []
  · simp [allKeys,zero]
  · exact List.mem_cons_of_mem _ (keys_iff.mpr ⟨zero,r,used,rfl⟩)

private theorem group_narrow {b : Block} (short : ∀ r ∈ b, r.2.length ≤ 2) (k : Clause Nat) :
    ∀ c ∈ group b k, c.length ≤ 2 := by
  intro c found
  obtain ⟨r,used,_,rfl⟩ := group_spec.mp found
  exact short r used

private theorem seen_elsewhere {b : Block} {k j : Clause Nat} {v : Nat} (diff : j ≠ k)
    (live : v ∈ (group b j).vars) : v ∈ (others b k).vars := by
  obtain ⟨c,used,bit,letter⟩ := CNF.mem_vars.mp live
  obtain ⟨r,here,via,rfl⟩ := group_spec.mp used
  apply CNF.mem_vars.mpr
  refine ⟨r.2,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨here,?_⟩,rfl⟩,bit,letter⟩
  simp [via,diff]

private theorem exclusive {b : Block} {k j : Clause Nat} {v : Nat} (own : v ∈ (group b k).vars)
    (off : v ∉ boundary b k) (live : v ∈ (group b j).vars) : j = k := by
  by_contra different
  exact off (boundary_mem.mpr ⟨own,seen_elsewhere different live⟩)

private theorem packed_eval (b : Block) (x a : Nat → Bool) :
    accepts (pack b) x a ↔
      ∀ k ∈ allKeys b, k.eval x = false → (summary (group b k) (boundary b k)).eval a = true := by
  constructor
  · intro yes k used off
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c seen
    exact (yes _ (List.mem_flatMap.mpr ⟨k,used,List.mem_map_of_mem seen⟩)).resolve_left (by simp [off])
  · intro none r used
    obtain ⟨k,key,rows⟩ := List.mem_flatMap.mp used
    obtain ⟨c,clause,rfl⟩ := List.mem_map.mp rows
    cases hit : k.eval x
    · exact Or.inr ((CNF.eval_eq_true_iff ..).mp (none k key hit) c clause)
    · exact Or.inl rfl

theorem pack_exact {b : Block} (short : ∀ r ∈ b, r.2.length ≤ 2) (x : Nat → Bool) :
    (∃ a, accepts (pack b) x a) ↔ ∃ a, accepts b x a := by
  classical
  have localExact (k : Clause Nat) (a : Nat → Bool) :=
    summary_exact (group_narrow short k) (fun _ h => (boundary_mem.mp h).1) a
  constructor
  · rintro ⟨a,packed⟩
    have witness (k : Clause Nat) (h : k ∈ allKeys b ∧ k.eval x = false) :
        Projects (group b k) (boundary b k) a :=
      (localExact k a).mp ((packed_eval b x a).mp packed k h.1 h.2)
    let localModel (k : Clause Nat) : Nat → Bool :=
      if active : k ∈ allKeys b ∧ k.eval x = false then Classical.choose (witness k active) else a
    have correct (k : Clause Nat) (h : k ∈ allKeys b ∧ k.eval x = false) :
        (group b k).eval (localModel k) = true ∧ Agree (boundary b k) (localModel k) a := by
      simpa only [localModel,dite_eq_left h] using Classical.choose_spec (witness k h)
    let owner (v : Nat) := ∃ k : Clause Nat, v ∈ (group b k).vars ∧ v ∉ boundary b k
    let merged (v : Nat) := if h : owner v then localModel (Classical.choose h) v else a v
    refine ⟨merged,fun r used => ?_⟩
    by_cases hit : r.1.eval x = true
    · exact Or.inl hit
    · apply Or.inr
      have active := correct r.1 ⟨row_key used,Bool.eq_false_of_not_eq_true hit⟩
      have row : r.2 ∈ group b r.1 := group_spec.mpr ⟨r,used,rfl,rfl⟩
      have same : r.2.eval merged = r.2.eval (localModel r.1) := by
        apply Clause.eval_congr
        intro l seen
        have live : l.1 ∈ (group b r.1).vars := CNF.mem_vars.mpr ⟨r.2,row,l.2,by simpa using seen⟩
        by_cases claimed : owner l.1
        · simp only [merged,dite_eq_left claimed]
          have details := Classical.choose_spec claimed
          rw [exclusive details.1 details.2 live]
        · simp only [merged,dite_eq_right claimed]
          exact (active.2 _ (by
            by_contra off
            exact claimed ⟨r.1,live,off⟩)).symm
      rw [same]
      exact (CNF.eval_eq_true_iff ..).mp active.1 _ row
  · rintro ⟨a,yes⟩
    refine ⟨a,(packed_eval b x a).mpr ?_⟩
    intro k _ off
    apply (localExact k a).mpr
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ _ => rfl⟩
    intro c seen
    obtain ⟨r,used,asKey,rfl⟩ := group_spec.mp seen
    exact (yes r used).resolve_left (by simp [asKey,off])

private theorem original_eval (q : Query) (x a : Nat → Bool) :
    q.1.eval (blend q.2 x a) = true ↔ accepts (splitRows q) x a := by
  constructor
  · intro yes r used
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
    have known := (CNF.eval_eq_true_iff ..).mp yes c seen
    rwa [eval_blend,Bool.or_eq_true] at known
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rw [eval_blend,Bool.or_eq_true]
    exact yes _ (List.mem_map_of_mem used)

private theorem packed_shape {q : Query} {r : GuardComponents.Row} (used : r ∈ pack (splitRows q)) :
    (∀ l ∈ r.1, l.1 ∈ q.2) ∧ (∀ l ∈ r.2, l.1 ∉ q.2) := by
  obtain ⟨k,key,rows⟩ := List.mem_flatMap.mp used
  obtain ⟨c,clause,rfl⟩ := List.mem_map.mp rows
  constructor
  · intro l found
    rcases List.mem_cons.mp key with zero | nonempty
    · subst k
      simp at found
    · obtain ⟨_,prior,rowUsed,eq⟩ := keys_iff.mp nonempty
      obtain ⟨d,_,pair⟩ := List.mem_map.mp rowUsed
      have keySame : inner q.2 d = k := (congrArg Prod.fst pair).trans eq
      rw [← keySame] at found
      simpa [inner] using (List.mem_filter.mp found).2
  · intro l found
    have name := (boundary_mem.mp ((summary_row clause).2 l found)).1
    obtain ⟨d,guard,sign,h⟩ := CNF.mem_vars.mp name
    obtain ⟨r,used,_,rfl⟩ := group_spec.mp guard
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
    simpa [outer] using (List.mem_filter.mp h).2

private theorem compress_eval (q : Query) (x a : Nat → Bool) :
    (compress q).eval (blend q.2 x a) = true ↔ accepts (pack (splitRows q)) x a := by
  have row (r : GuardComponents.Row) (used : r ∈ pack (splitRows q)) :
      Clause.eval (blend q.2 x a) (r.1 ++ r.2) = true ↔ r.1.eval x = true ∨ r.2.eval a = true := by
    obtain ⟨left,right⟩ := packed_shape used
    have near : r.1.eval (blend q.2 x a) = r.1.eval x :=
      Clause.eval_congr fun l found => by simp [blend,left l found]
    have far : r.2.eval (blend q.2 x a) = r.2.eval a :=
      Clause.eval_congr fun l found => by simp [blend,right l found]
    have combined : Clause.eval (blend q.2 x a) (r.1 ++ r.2) =
        (r.1.eval (blend q.2 x a) || r.2.eval (blend q.2 x a)) := by
      simp only [Clause.eval,List.any_append]
    rw [combined,near,far,Bool.or_eq_true]
  constructor
  · intro yes r used
    exact (row r used).mp ((CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem used))
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c found
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp found
    exact (row r used).mpr (yes r used)

theorem compress_exact {q : Query} (wide : narrow q = true) (x : Nat → Bool) :
    (∃ a, (compress q).eval (blend q.2 x a) = true) ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  have short : ∀ r ∈ splitRows q, r.2.length ≤ 2 :=
    fun r used => (GuardGroups.guardNarrow_exact _).mp wide _ (List.mem_map_of_mem used)
  simp only [compress_eval,original_eval]
  exact pack_exact short x

theorem compress_sat {q : Query} (wide : narrow q = true) :
    (compress q).Satisfiable ↔ q.1.Satisfiable := by
  have same (a : Nat → Bool) : blend q.2 a a = a := by
    funext v
    simp [blend]
  constructor <;> rintro ⟨a,yes⟩
  · obtain ⟨b,sat⟩ := (compress_exact wide a).mp ⟨a,by simpa only [same] using yes⟩
    exact ⟨_,sat⟩
  · obtain ⟨b,sat⟩ := (compress_exact wide a).mpr ⟨a,by simpa only [same] using yes⟩
    exact ⟨_,sat⟩

def after (q : Query) : Option Bool := if narrow q then GuardUnits.run (compress q,q.2) else none

def run (q : Query) : Option Bool := (GuardUnits.run q).orElse (fun _ => after q)

theorem after_exact {q : Query} {b : Bool} (found : after q = some b) :
    b = true ↔ q.1.Satisfiable := by
  by_cases wide : narrow q = true
  · have prior : GuardUnits.run (compress q,q.2) = some b := by simpa [after,wide] using found
    exact (GuardUnits.run_exact prior).trans (compress_sat wide)
  · simp [after,wide] at found

theorem run_exact {q : Query} {b : Bool} (found : run q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases old : GuardUnits.run q with
  | none => exact after_exact (by simpa [run,old] using found)
  | some first =>
    have same : first = b := by simpa [run,old] using found
    exact GuardUnits.run_exact (same ▸ old)

end CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate
