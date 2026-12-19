import ResidualConditionalHornTwoPins

namespace CanonicalResidual.ConditionalHornPairs
namespace TwoPins

open Cslib.Logic.PL
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (Head clause)

set_option maxRecDepth 19500
set_option maxHeartbeats 3300000

def compressTails (ts : List (Option Lit)) : List (Option Lit) :=
  let unique := ts.dedup
  if unique.contains none || decide (2 < unique.length) then [none] else unique

def compact (rs : List Occurrence) : List Occurrence :=
  (heads rs).flatMap fun h => (compressTails (tails rs h)).map (h, ·)

theorem compress_size (ts : List (Option Lit)) : (compressTails ts).length ≤ 2 := by
  simp only [compressTails]
  split
  · decide
  next no =>
    exact Nat.le_of_not_gt (fun h => no (by simp [h]))

def tailSurvives (t : Option Lit) (u : Nat) (a : Bool) (v : Nat) (b : Bool) : Prop :=
  t ≠ some (u,a) ∧ (t.filter fun l => l.1 != u) ≠ some (v,b)

private theorem tail_none (u : Nat) (a : Bool) (v : Nat) (b : Bool) :
    tailSurvives none u a v b := by simp [tailSurvives]

private theorem tail_fails {t : Option Lit} {u v : Nat} {a b : Bool}
    (bad : ¬ tailSurvives t u a v b) : t = some (u,a) ∨ t = some (v,b) := by
  unfold tailSurvives at bad
  by_cases first : t = some (u,a)
  · exact .inl first
  · simp [first] at bad
    exact .inr bad.1

theorem compress_tail_survival (ts : List (Option Lit)) (u : Nat) (a : Bool) (v : Nat) (b : Bool) :
    (∃ t ∈ compressTails ts,tailSurvives t u a v b) ↔ (∃ t ∈ ts,tailSurvives t u a v b) := by
  simp only [compressTails]
  split
  next collapse =>
    suffices ∃ t ∈ ts,tailSurvives t u a v b by
      exact iff_of_true ⟨none,List.mem_singleton_self _,tail_none ..⟩ this
    rcases Bool.or_eq_true_iff.mp collapse with binary | many
    · have found : none ∈ ts := List.mem_dedup.mp (List.contains_iff_mem.mp binary)
      exact ⟨none,found,tail_none ..⟩
    · have wide : 2 < ts.dedup.length := of_decide_eq_true many
      by_contra! all
      have sub : ts.dedup ⊆ [some (u,a),some (v,b)] := by
        intro t found
        simpa using tail_fails (all t (List.mem_dedup.mp found))
      have bound := (List.nodup_dedup ts).length_le_of_subset sub
      simp at bound
      omega
  next _ => simp only [List.mem_dedup]

private theorem head_mem {rs : List Occurrence} {h : Head} {t : Option Lit} (hit : (h,t) ∈ rs) :
    h ∈ heads rs := List.mem_dedup.mpr (List.mem_map_of_mem hit)

private theorem tails_mem {rs : List Occurrence} {h : Head} {t : Option Lit} :
    t ∈ tails rs h ↔ (h,t) ∈ rs := by
  simp [tails,List.mem_map,List.mem_filter]

private theorem compact_mem {rs : List Occurrence} {h : Head} {t : Option Lit} :
    (h,t) ∈ compact rs ↔ h ∈ heads rs ∧ t ∈ compressTails (tails rs h) := by
  simp [compact,List.mem_flatMap,List.mem_map]

private theorem branch_after_mem (rs : List Occurrence) (u : Nat) (a : Bool)
    (v : Nat) (b : Bool) (r : Row) :
    r ∈ branch (advance rs u a) v b ↔
      ∃ h t,(h,t) ∈ rs ∧ away h u = true ∧ away h v = true ∧ tailSurvives t u a v b ∧ clause h = r := by
  constructor
  · intro hit
    obtain ⟨p,keep,eq⟩ := List.mem_map.mp hit
    obtain ⟨mid,second⟩ := List.mem_filter.mp keep
    obtain ⟨⟨h,t⟩,source,first⟩ := List.mem_filterMap.mp mid
    change advanceOne (h,t) u a = some p at first
    unfold advanceOne at first
    split at first
    next retained =>
      obtain rfl := (Option.some.inj first).symm
      have ⟨clearU,notU⟩ : away h u = true ∧ t ≠ some (u,a) := by
        simpa [survives] using retained
      have ⟨clearV,notV⟩ : away h v = true ∧ (t.filter fun l => l.1 != u) ≠ some (v,b) := by
        simpa [survives] using second
      exact ⟨h,t,source,clearU,clearV,⟨notU,notV⟩,eq⟩
    next => contradiction
  · rintro ⟨h,t,source,clearU,clearV,⟨notU,notV⟩,eq⟩
    let p : Occurrence := (h,t.filter fun l => l.1 != u)
    have mid : p ∈ advance rs u a := List.mem_filterMap.mpr
      ⟨(h,t),source,by simp [advanceOne,survives,clearU,notU,p]⟩
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mid,by
      simp [p,survives,clearV,notV]⟩,eq⟩

theorem compact_branch_mem (rs : List Occurrence) (u : Nat) (a : Bool) (v : Nat) (b : Bool)
    (r : Row) :
    r ∈ branch (advance (compact rs) u a) v b ↔ r ∈ branch (advance rs u a) v b := by
  rw [branch_after_mem,branch_after_mem]
  constructor
  · rintro ⟨h,t,used,hu,hv,keep,shape⟩
    obtain ⟨s,source,works⟩ := (compress_tail_survival (tails rs h) u a v b).mp
      ⟨t,(compact_mem.mp used).2,keep⟩
    exact ⟨h,s,tails_mem.mp source,hu,hv,works,shape⟩
  · rintro ⟨h,t,used,hu,hv,keep,shape⟩
    obtain ⟨s,source,works⟩ := (compress_tail_survival (tails rs h) u a v b).mpr
      ⟨t,tails_mem.mpr used,keep⟩
    exact ⟨h,s,compact_mem.mpr ⟨head_mem used,source⟩,hu,hv,works,shape⟩

private theorem width_restrict {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool) :
    ∀ r ∈ f.restrict v b,r.length ≤ 3 := by
  intro r found
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp found
  exact (List.length_filter_le ..).trans (width s hs)

def childData (rs : List Occurrence) (u : Nat) (a : Bool) : List Occurrence :=
  pack (advance rs u a)

theorem twice_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (u : Nat) (a : Bool)
    (v : Nat) (b : Bool) (mask : Nat → Bool) :
    (branch (childData (compact (recorded f)) u a) v b).eval mask =
      (Orientation.checks ((f.restrict u a).restrict v b)).eval mask := by
  rw [← branch_exact (width_restrict width u a) v b mask,recorded_restrict width]
  apply Bool.eq_iff_iff.mpr
  simp only [childData,CNF.eval_eq_true_iff,indexed_branch_mem,compact_branch_mem]

private theorem advance_keeps_clear {rs : List Occurrence} {p : Occurrence} {u : Nat} {a : Bool}
    (found : p ∈ advance rs u a) (b : Bool) : survives p u b = true := by
  obtain ⟨⟨h,t⟩,_,hit⟩ := List.mem_filterMap.mp found
  change advanceOne (h,t) u a = some p at hit
  unfold advanceOne at hit
  split at hit
  next first =>
    obtain rfl := (Option.some.inj hit).symm
    have apart := (Bool.and_eq_true_iff.mp first).1
    have tail : (t.filter fun l => l.1 != u) ≠ some (u,b) := by
      intro bad
      simpa using (Option.filter_eq_some_iff.mp bad).2
    simp [survives,apart,tail]
  next => contradiction

private theorem packed_unpinned_mem (rs : List Occurrence) (r : Row) :
    r ∈ unpinned (pack rs) ↔ r ∈ unpinned rs := by
  simp [unpinned,pack,heads,List.mem_map]

private theorem packed_after_unpinned_mem (rs : List Occurrence) (u : Nat) (a : Bool) (r : Row) :
    r ∈ unpinned (childData rs u a) ↔ r ∈ branch (advance rs u a) u a := by
  rw [childData,packed_unpinned_mem]
  have whole : (advance rs u a).filter (fun p => survives p u a) = advance rs u a :=
    List.filter_eq_self.mpr (fun _ h => advance_keeps_clear h a)
  simp [branch,whole,unpinned]

theorem child_unpinned_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (u : Nat) (a : Bool)
    (mask : Nat → Bool) :
    (unpinned (childData (compact (recorded f)) u a)).eval mask =
      (Orientation.checks (f.restrict u a)).eval mask := by
  rw [← unpinned_exact (width_restrict width u a) mask,recorded_restrict width]
  apply Bool.eq_iff_iff.mpr
  change CNF.eval mask (unpinned (childData (compact (recorded f)) u a)) = true ↔
    CNF.eval mask (unpinned (childData (recorded f) u a)) = true
  simp only [CNF.eval_eq_true_iff,packed_after_unpinned_mem,compact_branch_mem]

#print axioms child_unpinned_exact

#print axioms compress_size
#print axioms compress_tail_survival
#print axioms compact_branch_mem
#print axioms twice_exact

end TwoPins
end CanonicalResidual.ConditionalHornPairs
