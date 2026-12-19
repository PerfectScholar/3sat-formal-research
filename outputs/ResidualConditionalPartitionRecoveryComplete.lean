import ResidualConditionalPartitionRecovery

namespace CanonicalResidual.ConditionalPartitionParity.Recovery

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SignedAffineStamps (analyze stamps)

private theorem labels_of_fixed_pair {F : Board} (live : XORSAT.Satisfiable F)
    {u v : Nat} (apart : u ≠ v) {rhs : Bool}
    (law : ∀ a : Assignment,F.Holds a → (a u ^^ a v) = rhs) :
    u ∈ XORSAT.labels F ∧ v ∈ XORSAT.labels F := by
  have first {u v : Nat} (apart : u ≠ v)
      (law : ∀ a : Assignment,F.Holds a → (a u ^^ a v) = rhs) : u ∈ XORSAT.labels F := by
    by_contra missing
    obtain ⟨a,on⟩ := live
    let other := Function.update a u (!a u)
    have preserved : F.Holds other := by
      intro e used
      have same : e.vars.map other = e.vars.map a := by
        apply List.map_congr_left
        intro w seen
        have away : w ≠ u := fun eq => missing (XORSAT.mem_labels.mpr ⟨e,used,eq ▸ seen⟩)
        exact Function.update_of_ne away _ _
      simpa only [AffineEquation.Holds,same] using on e used
    have before := law a on
    have after := law other preserved
    have flip : other u = !a u := Function.update_self ..
    have keep : other v = a v := Function.update_of_ne apart.symm _ _
    rw [flip,keep] at after
    have same := after.trans before.symm
    cases x : a u <;> cases y : a v <;> simp [x,y] at same
  exact ⟨first apart law,first apart.symm (fun a on => by simpa [Bool.xor_comm] using law a on)⟩

private theorem model_guard {g : Nat} {b : Bool} {cs : List Cell} {a : Assignment}
    (h : Model (g,b,cs) a) : a g = b := by
  obtain ⟨bits,rfl⟩ := h
  simp [point,base,shift,moving]

private theorem same_phase (g : Nat) (cs : List Cell) (b : Bool) :
    atPhase (g,cs,cs) b = (g,b,cs) := by cases b <;> rfl

theorem candidate_complete {p : Request} {input : List Cell}
    (presents : ∀ a : Assignment,(pinned p).Holds a ↔ Model (p.1.1,p.1.2,input) a)
    (a : Assignment) : Model (chart p) a → (pinned p).Holds a := by
  have live : XORSAT.Satisfiable (pinned p) :=
    ⟨_,(presents _).mpr ⟨fun _ => false,rfl⟩⟩
  let s : Switch := (p.1.1,input,input)
  have representation (w : Assignment) : (pinned p).Holds w ↔ InPhase s p.1.2 w := by
    rw [presents]
    unfold InPhase Model
    rw [show atPhase s p.1.2 = (p.1.1,p.1.2,input) from same_phase ..]
  intro proposed
  apply (representation a).mpr
  apply (phase_exact ..).mpr
  refine ⟨model_guard proposed,fun u v ug vg tie => ?_⟩
  by_cases eq : u = v
  · subst v
    cases a u <;> cases base (atPhase s p.1.2) u <;> decide
  · have law (w : Assignment) (valid : (pinned p).Holds w) :
        (w u ^^ w v) = (base (atPhase s p.1.2) u ^^ base (atPhase s p.1.2) v) :=
      ((phase_exact ..).mp ((representation w).mp valid)).2 u v ug vg tie
    obtain ⟨left,right⟩ := labels_of_fixed_pair live eq law
    exact chart_covers_pair live ug vg left right law proposed

theorem recover_complete (p : Request) :
    (recover p).isSome = true ↔ ∃ cs : List Cell,
      ∀ a : Assignment,(pinned p).Holds a ↔ Model (p.1.1,p.1.2,cs) a := by
  constructor
  · intro found
    cases r : recover p with
    | none => simp [r] at found
    | some cs => exact ⟨cs,recover_exact r⟩
  · rintro ⟨cs,presents⟩
    have passes : (pinned p).all (localTest (chart p)) = true := by
      apply List.all_eq_true.mpr
      intro e used
      apply (localTest_exact ..).mpr
      intro bits
      exact candidate_complete presents _ ⟨bits,rfl⟩ e used
    simp [recover,passes]

theorem recovered_size {p : Request} {cs : List Cell} (hit : recover p = some cs) :
    cs.length ≤ (XORSAT.labels (pinned p)).length := by
  change (if (pinned p).all (localTest (chart p)) then some (cells p) else none) = some cs at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    simp only [cells,List.length_map]
    exact (List.length_filter_le ..).trans (by simp [analyze,stamps])
  · cases hit

end CanonicalResidual.ConditionalPartitionParity.Recovery
