import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrder

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface

open CoverEliminate.Scope (Scopes)
open Blocks (Walk Schedules Together boundary_iff names_self together_trim)

def Clique (ss : Scopes) (labels : List Nat) : Prop :=
  labels.Nodup ∧ ∀ x ∈ labels, ∀ y ∈ labels, Together ss x y

theorem clique_carry {width : Nat} {ss out : Scopes} {order labels : List Nat}
    (walk : Walk width ss order out) (large : width + 1 < labels.length)
    (clique : Clique ss labels) : Clique out labels := by
  induction walk with
  | nil => exact clique
  | @step start rest v later _ fits _ ih =>
    obtain ⟨distinct,meet⟩ := clique
    have away : v ∉ labels := by
      intro hv
      have into : labels.erase v ⊆ Scope.boundary start v := by
        intro x hx
        have ne : x ≠ v := by
          intro equal
          subst x
          exact distinct.not_mem_erase hx
        exact boundary_iff.mpr ⟨meet x (List.mem_of_mem_erase hx) v hv,ne⟩
      have enough := (distinct.sublist List.erase_sublist).length_le_of_subset into
      have length := List.length_erase_add_one hv
      omega
    apply ih
    refine ⟨distinct,fun x hx y hy => together_trim.mpr ⟨?_,?_,.inl (meet x hx y hy)⟩⟩
    · exact fun equal => away (equal ▸ hx)
    · exact fun equal => away (equal ▸ hy)

theorem clique_blocks_schedule {width : Nat} {ss : Scopes} {order labels : List Nat}
    (large : width + 1 < labels.length) (clique : Clique ss labels) :
    ¬Schedules width ss order := by
  rintro ⟨out,walk,empty⟩
  have remaining := clique_carry walk large clique
  cases labels with
  | nil => simp at large
  | cons v rest =>
    have active := names_self.mpr (remaining.2 v List.mem_cons_self v List.mem_cons_self)
    simp [empty] at active

def binaryClique (n : Nat) : Scopes :=
  (List.range n).flatMap (fun x => (List.range n).map (fun y => [x,y]))

theorem binaryClique_rows {n : Nat} {r : List Nat} (used : r ∈ binaryClique n) : r.length = 2 := by
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp inside
  rfl

theorem binaryClique_complete (n : Nat) : Clique (binaryClique n) (List.range n) := by
  refine ⟨List.nodup_range,fun x hx y hy => ⟨[x,y],?_,by simp,by simp⟩⟩
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩

theorem binaryClique_refuses {k width n : Nat} (large : width + 1 < n) :
    schedule k width (binaryClique n) = none := by
  cases h : schedule k width (binaryClique n) with
  | none => rfl
  | some order =>
    exact (clique_blocks_schedule (by simpa only [List.length_range] using large)
      (binaryClique_complete n) (schedule_valid h)).elim

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface
