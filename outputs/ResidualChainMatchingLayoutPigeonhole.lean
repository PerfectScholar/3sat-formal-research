import ResidualChainMatchingLayoutView
import ResidualChainMatchingPigeonhole

namespace CanonicalResidual.ChainMatching.Layout

open Cslib.Logic.PL
open CNF (PHPExtVar pigeonholeExt mem_pigeonholeExt phpStartClause phpStopClause phpStepClause phpExtHoleClause)

set_option maxHeartbeats 900000
set_option maxRecDepth 19000

private abbrev source {m n : Nat} (label : PHPExtVar m n ↪ Nat) : CNF Nat := (pigeonholeExt m n).relabel label

private theorem mapped_step {m n : Nat} (label : PHPExtVar m n ↪ Nat) (i : Fin m) (j : Fin n) :
    (phpStepClause i j).relabel label = sourceClause
      (label (.inr (i,j.castSucc)),label (.inl (i,j)),label (.inr (i,j.succ))) := rfl

theorem pigeonhole_flag {m n : Nat} (label : PHPExtVar m n ↪ Nat) (i : Fin m) (j : Fin (n+1)) :
    label (.inr (i,j)) ∈ flags (source label) := by
  apply flags_exact.mpr
  by_cases middle : j.val < n
  · let k : Fin n := ⟨j.val,middle⟩
    have same : k.castSucc = j := Fin.ext rfl
    have listed : phpStepClause i k ∈ pigeonholeExt m n := mem_pigeonholeExt.mpr (.inr (.inr (.inl ⟨i,k,rfl⟩)))
    refine .inr ⟨(phpStepClause i k).relabel label,List.mem_map_of_mem listed,by simp [Clause.relabel,phpStepClause],?_⟩
    simp [mapped_step,sourceClause,same]
  · have last : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
    have listed : phpStopClause n i ∈ pigeonholeExt m n := mem_pigeonholeExt.mpr (.inr (.inl ⟨i,rfl⟩))
    exact .inl ⟨false,last.symm ▸ List.mem_map_of_mem (f := Clause.relabel label) listed⟩

theorem pigeonhole_ticket {m n : Nat} (label : PHPExtVar m n ↪ Nat) (i : Fin m) (j : Fin n) :
    label (.inl (i,j)) ∉ flags (source label) := by
  intro found
  rcases flags_exact.mp found with ⟨b,unit⟩ | ⟨r,used,width,sign⟩
  · obtain ⟨r,used,equal⟩ := List.mem_map.mp unit
    rcases mem_pigeonholeExt.mp used with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,l,rfl⟩ | ⟨k,l,o,_,rfl⟩ <;>
      simp [Clause.relabel,Prod.map,phpStartClause,phpStopClause,phpStepClause,phpExtHoleClause,
        label.apply_eq_iff_eq] at equal
  · obtain ⟨q,seen,rfl⟩ := List.mem_map.mp used
    rcases mem_pigeonholeExt.mp seen with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,l,rfl⟩ | ⟨k,l,o,_,rfl⟩
    · simp [Clause.relabel,phpStartClause] at width
    · simp [Clause.relabel,phpStopClause] at width
    · simp [mapped_step,sourceClause,label.apply_eq_iff_eq] at sign
    · simp [Clause.relabel,phpExtHoleClause] at width

private theorem pigeonhole_triple {m n : Nat} (label : PHPExtVar m n ↪ Nat) {r : Clause Nat}
    (used : r ∈ source label) (width : r.length = 3) :
    ∃ i : Fin m, ∃ j : Fin n, r = (phpStepClause i j).relabel label := by
  obtain ⟨q,seen,rfl⟩ := List.mem_map.mp used
  rcases mem_pigeonholeExt.mp seen with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,i',j,_,rfl⟩
  · simp [Clause.relabel,phpStartClause] at width
  · simp [Clause.relabel,phpStopClause] at width
  · exact ⟨i,j,rfl⟩
  · simp [Clause.relabel,phpExtHoleClause] at width

theorem pigeonhole_layout_view {m n : Nat} (label : PHPExtVar m n ↪ Nat) {f : CNF Nat}
    (reorder : Arranged f (source label)) : SameView (layout f) (source label) := by
  apply view_of_arrangement reorder
  · intro r used size
    obtain ⟨i,j,rfl⟩ := pigeonhole_triple label used size
    exact ⟨_,mapped_step label i j⟩
  · intro e used
    obtain ⟨i,j,same⟩ := pigeonhole_triple label used rfl
    rw [mapped_step] at same
    have edgeEq := Option.some.inj (by
      have read := congrArg readEdge same
      simpa [readEdge,sourceClause] using read : some e = some
        (label (.inr (i,j.castSucc)),label (.inl (i,j)),label (.inr (i,j.succ))))
    subst e
    exact ⟨pigeonhole_flag label i j.succ,pigeonhole_ticket label i j⟩

theorem rejects_arranged_pigeonhole {m n : Nat} (label : PHPExtVar m n ↪ Nat) {f : CNF Nat}
    (reorder : Arranged f (source label)) (crowded : n < m) : reject (layout f) = true := by
  have view := pigeonhole_layout_view label reorder
  change SameView (layout f) ((pigeonholeExt m n).relabel label) at view
  rw [← family_eq_pigeonhole label] at view
  exact reject_family_view view (flag_distinct label) crowded

end CanonicalResidual.ChainMatching.Layout
