import ResidualWidePairCapacitySeparatedMenus

/-! Two occupied classes cannot exhaust a three-literal menu whose
literals lie in distinct classes. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit Family Support letters letters_mem)
open OneRowAbsorption (seed_model_iff)
open ChoiceMatching.Relations.Capacity (WedgeClosed run_returns_iff)

set_option maxHeartbeats 1800000

structure Menus (rows : CNF Nat) (cls : Nat → Nat) : Prop where
  width : ∀ r ∈ rows,r.length = 3
  separated : ∀ r ∈ rows,(r.map fun l => cls l.1).Nodup

private theorem spare {rows : CNF Nat} {cls : Nat → Nat}
    (menus : Menus rows cls) {r : Clause Nat} (used : r ∈ rows) (x y : Nat) :
    ∃ l ∈ r,cls l.1 ≠ x ∧ cls l.1 ≠ y := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (menus.width r used)
  have separate := menus.separated _ used
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,or_false,not_false_eq_true,and_true] at separate
  by_contra no
  have occupied (l : Lit) (seen : l ∈ [a,b,c]) : cls l.1 = x ∨ cls l.1 = y := by
    by_contra! outside
    exact no ⟨l,seen,outside⟩
  have ha := occupied a (by simp)
  have hb := occupied b (by simp)
  have hc := occupied c (by simp)
  omega

theorem menus_nodup {rows : CNF Nat} {cls : Nat → Nat} (menus : Menus rows cls) :
    ∀ r ∈ rows,r.Nodup := fun r used => List.Nodup.of_map (fun l : Lit => cls l.1) (menus.separated r used)

theorem seed_fixed_of_separation {f : CNF Nat} {cls : Nat → Nat}
    (menus : Menus (wideRows f) cls)
    (independent : ∀ l ∈ letters (wideRows f),∀ r ∈ letters (wideRows f),
      cls l.1 ≠ cls r.1 → (l,r) ∈ (prepare f).2.2) :
    close (prepare f).2.1 (prepare f).2.2 = (prepare f).2.2 := by
  let seed := (prepare f).2.2
  let p := (prepare f).2.1
  have stable : step p seed = seed := by
    unfold step
    apply List.filter_eq_self.mpr
    rintro ⟨l,r⟩ used
    have ⟨namedL,namedR,_⟩ := seed_model_iff.mp used
    have next : (l,r) ∈ step p seed := by
      refine (step_mem namedL namedR).mpr ⟨used,?_⟩
      intro row shows
      obtain ⟨w,hw,awayL,awayR⟩ := spare menus shows (cls l.1) (cls r.1)
      have namedW := letters_mem.mpr ⟨row,shows,hw⟩
      exact ⟨w,hw,independent l namedL w namedW awayL.symm,independent r namedR w namedW awayR.symm⟩
    exact (List.mem_filter.mp next).2
  have noneRemoved (n : Nat) : (step p)^[n] seed = seed := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,stable]
  unfold close
  rw [(run_repr p seed seed.length).1]
  exact noneRemoved _

theorem misses_false_of_separation {rows : CNF Nat} {seed : Family} {cls : Nat → Nat}
    (menus : Menus rows cls)
    (independent : ∀ l ∈ letters rows,∀ r ∈ letters rows,cls l.1 ≠ cls r.1 → (l,r) ∈ seed) :
    misses rows seed = false := by
  apply Bool.eq_false_iff.mpr
  intro no
  obtain ⟨r,hr,s,hs,empty⟩ := misses_mem.mp no
  obtain ⟨l,hl,_,_⟩ := spare menus hr 0 0
  obtain ⟨k,hk,apart,_⟩ := spare menus hs (cls l.1) (cls l.1)
  exact empty l hl k hk (independent l (letters_mem.mpr ⟨r,hr,hl⟩) k
    (letters_mem.mpr ⟨s,hs,hk⟩) apart.symm)

theorem rows_survive_of_diagonal {rows : CNF Nat} {seed : Family}
    (diagonal : ∀ l ∈ letters rows,(l,l) ∈ seed) : liveRows rows seed = rows := by
  change (rows.map fun r => r.filter fun l => seed.contains (l,l)) = rows
  conv_rhs => rw [← List.map_id rows]
  apply List.map_congr_left
  intro r used
  apply List.filter_eq_self.mpr
  exact fun l hl => List.contains_iff_mem.mpr (diagonal l (letters_mem.mpr ⟨r,used,hl⟩))

theorem inspect_declines_iff_of_separation {f : CNF Nat} {cls : Nat → Nat}
    (menus : Menus (wideRows f) cls) (live : (base f).Satisfiable)
    (independent : ∀ l ∈ letters (wideRows f),∀ r ∈ letters (wideRows f),
      cls l.1 ≠ cls r.1 → (l,r) ∈ (prepare f).2.2)
    (diagonal : ∀ l ∈ letters (wideRows f),(l,l) ∈ (prepare f).2.2)
    (sparse : TriangleFree (prepare f).2.2 (wideRows f)) :
    inspect f = none ↔ ¬ WedgeClosed (compat (prepare f).2.2) (ChoicePair.options (wideRows f).zipIdx) := by
  have alive : (prepare f).1 = false :=
    Bool.eq_false_iff.mpr fun dead => (GuardImplicationTable.conflict_exact (base_width f)).mp dead |>.elim live
  have fixed := seed_fixed_of_separation menus independent
  have noMiss := misses_false_of_separation menus independent
  have survives := rows_survive_of_diagonal diagonal
  have matching := relaxation_passes menus.width (menus_nodup menus) sparse
  have specification : (allocation (compat (prepare f).2.2) (wideRows f)).isSome = true ↔
      WedgeClosed (compat (prepare f).2.2) (ChoicePair.options (wideRows f).zipIdx) :=
    run_returns_iff (compat_symm _)
  rw [← specification]
  change (if (prepare f).1 then some false else
    let g := close (prepare f).2.1 (prepare f).2.2
    if misses (wideRows f) g then some false else tryAlloc (wideRows f) g) = none ↔ _
  cases result : allocation (compat (prepare f).2.2) (wideRows f) <;>
    simp [alive,fixed,noMiss,tryAlloc,survives,result,matching]

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus

