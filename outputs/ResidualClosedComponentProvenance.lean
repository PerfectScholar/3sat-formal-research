import ResidualClosedComponentSaturation
import ResidualPureSweep

/-! A surviving nonempty row is its source row restricted to the current live names. -/
namespace CanonicalResidual.ClosedComponentSqueeze.Provenance

open Cslib.Logic.PL
open SemanticSupport.ForcedFlood (guard_row_kind)
open SemanticSupport.ForcedFlood.Detach (learned squeeze)

set_option maxHeartbeats 1500000

def slice (g : CNF Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => g.vars.contains l.1)

def From (g f : CNF Nat) : Prop :=
  ∀ r ∈ g, r ≠ [] → ∃ q ∈ f, r = slice g q

theorem mem_slice {g : CNF Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ slice g r ↔ l ∈ r ∧ l.1 ∈ g.vars := by
  simp [slice]

theorem slice_self {g : CNF Nat} {r : Clause Nat} (used : r ∈ g) : slice g r = r := by
  apply List.filter_eq_self.mpr
  intro l inside
  exact List.contains_iff_mem.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,inside⟩)

theorem of_subset {g f : CNF Nat} (contained : g ⊆ f) : From g f :=
  fun r hr _ => ⟨r,contained hr,(slice_self hr).symm⟩

theorem names_subset {g f : CNF Nat} (traces : From g f) : g.vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨q,hq,eq⟩ := traces r hr (List.ne_nil_of_mem hl)
  exact CNF.mem_vars.mpr ⟨q,hq,b,(mem_slice.mp (eq ▸ hl)).1⟩

theorem slice_absorb {g h : CNF Nat} (subset : g.vars ⊆ h.vars) (r : Clause Nat) :
    slice g (slice h r) = slice g r := by
  unfold slice
  rw [List.filter_filter]
  apply List.filter_congr
  intro l _
  cases found : g.vars.contains l.1
  · rfl
  · have broader := List.contains_iff_mem.mpr (subset (List.contains_iff_mem.mp found))
    simp only [broader,Bool.and_true]

theorem trans {g h f : CNF Nat} (first : From g h) (second : From h f) : From g f := by
  intro r hr nonempty
  obtain ⟨q,hq,eq⟩ := first r hr nonempty
  have qNonempty : q ≠ [] := fun nil => nonempty (by simp [eq,nil,slice])
  obtain ⟨p,hp,before⟩ := second q hq qNonempty
  exact ⟨p,hp,by rw [eq,before,slice_absorb (names_subset first)]⟩

theorem trim_from (cap : Nat) (f : CNF Nat) : From (trim cap f) f := by
  intro r hr nonempty
  exact ⟨r,(trim_origin hr nonempty).1,(slice_self hr).symm⟩

private theorem squeeze_full {cap : Nat} {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ squeeze cap f) (nonempty : r ≠ []) :
    ∃ q ∈ f, r = q.filter (fun l => decide (l.1 ∉ ((f ++ learned cap f).unitTrail.map Prod.fst).toFinset)) := by
  let augmented := f ++ learned cap f
  have source : r ∈ augmented.unitPropagate := used
  have reduced := source
  rw [CNF.unitPropagate_eq_restrictList] at reduced
  obtain ⟨q,hq,eq⟩ := HornPair.restrictList_view reduced
  rcases List.mem_append.mp hq with old | new
  · exact ⟨q,old,eq⟩
  · have sub : r.Sublist q := eq ▸ List.filter_sublist
    rcases guard_row_kind new with nil | ⟨l,_,single⟩
    · exact (nonempty (List.sublist_nil.mp (nil ▸ sub))).elim
    · have length : r.length ≤ 1 := by simpa [single] using sub.length_le
      have positive := List.length_pos_of_ne_nil nonempty
      exact (CNF.length_ne_one_of_mem_unitPropagate source (by omega)).elim

theorem squeeze_from (cap : Nat) (f : CNF Nat) : From (squeeze cap f) f := by
  intro r used nonempty
  obtain ⟨q,hq,eq⟩ := squeeze_full used nonempty
  let augmented := f ++ learned cap f
  refine ⟨q,hq,eq.trans ?_⟩
  apply List.filter_congr
  intro l atSource
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.contains_iff_mem]
  constructor
  · intro off
    have atRow : l ∈ r := eq.symm ▸ List.mem_filter.mpr ⟨atSource,decide_eq_true off⟩
    exact CNF.mem_vars.mpr ⟨r,used,l.2,atRow⟩
  · intro live
    have asList : l.1 ∈ augmented.unitPropagate.vars.toFinset := List.mem_toFinset.mpr live
    exact (Finset.mem_sdiff.mp (augmented.vars_unitPropagate_subset asList)).2

attribute [local irreducible] trim squeeze in
theorem normalize_from (cap : Nat) (f : CNF Nat) : From (normalize cap f) f := by
  rw [normalize]
  exact trans (trim_from _ _) (trans (squeeze_from _ _) (trim_from _ _))

theorem normalize_no_units {cap : Nat} {f : CNF Nat} {r : Clause Nat} (used : r ∈ normalize cap f) :
    r.length ≠ 1 := by
  intro one
  have nonempty : r ≠ [] := by intro nil; simp [nil] at one
  exact CNF.length_ne_one_of_mem_unitPropagate (trim_origin used nonempty).1 one

namespace Repeated

open Saturation (State advance result)

attribute [local irreducible] normalize

private theorem step_cases (cap : Nat) (s : State) :
    (advance cap s).1 = s.1 ∨ (advance cap s).1 = normalize cap s.1 ∨ (advance cap s).1 = [[]] := by
  by_cases done : s.2 = true
  · exact .inl (by rw [advance,ite_eq_left done])
  · rw [advance,ite_eq_right done]
    by_cases rejected : Probe.emptyRow (normalize cap s.1) = true
    · exact .inr (.inr (by rw [Saturation.finish,ite_eq_left rejected]))
    · rw [Saturation.finish,ite_eq_right rejected]
      by_cases smaller : (normalize cap s.1).numVars < s.1.numVars
      · exact .inr (.inl (by rw [ite_eq_left smaller]))
      · exact .inl (by rw [ite_eq_right smaller])

private theorem step_from (cap : Nat) (s : State) : From (advance cap s).1 s.1 := by
  rcases step_cases cap s with unchanged | moved | rejected
  · rw [unchanged]
    exact of_subset (fun _ h => h)
  · rw [moved]
    exact normalize_from cap s.1
  · rw [rejected]
    intro r used nonempty
    exact (nonempty (List.mem_singleton.mp used)).elim

theorem result_from (cap : Nat) (f : CNF Nat) : From (result cap f) f := by
  have iterate (n : Nat) : From (((advance cap)^[n] (f,false)).1) f := by
    induction n with
    | zero => exact of_subset (fun _ h => h)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact trans (step_from cap _) ih
  exact iterate _

theorem result_no_units (cap : Nat) {f : CNF Nat} (noUnits : ∀ r ∈ f,r.length ≠ 1) :
    ∀ r ∈ result cap f,r.length ≠ 1 := by
  have iterate (n : Nat) : ∀ r ∈ ((advance cap)^[n] (f,false)).1,r.length ≠ 1 := by
    induction n with
    | zero => exact noUnits
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases step_cases cap ((advance cap)^[n] (f,false)) with unchanged | moved | rejected
      · simpa only [unchanged] using ih
      · rw [moved]
        exact fun _ hr => normalize_no_units hr
      · rw [rejected]
        intro r used
        obtain rfl := List.mem_singleton.mp used
        decide
  exact iterate _

def prepared (cap : Nat) (f : CNF Nat) : CNF Nat :=
  PureSweep.prepare (result cap (normalize cap f)).dedup

theorem prepared_from (cap : Nat) (f : CNF Nat) : From (prepared cap f) f := by
  apply trans (h := result cap (normalize cap f))
  · exact of_subset (fun _ hr => List.mem_dedup.mp ((PureSweep.prepare_sublist _).subset hr))
  · exact trans (result_from _ _) (normalize_from _ _)

theorem prepared_no_units {cap : Nat} {f : CNF Nat} {r : Clause Nat} (used : r ∈ prepared cap f) :
    r.length ≠ 1 :=
  result_no_units cap (fun _ hr => normalize_no_units hr) r
    (List.mem_dedup.mp ((PureSweep.prepare_sublist _).subset used))

end Repeated

end CanonicalResidual.ClosedComponentSqueeze.Provenance
