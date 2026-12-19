import ResidualFanoRectangleBinaryHeader

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.BinaryHeader

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open Projection (packet)
open TwoTerminal (localRows touches_iff)

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

private theorem one_flat {xs : List Nat} {i : Nat} {a : CNF Nat}
    (once : xs.Nodup) (used : i ∈ xs) :
    (xs.flatMap fun x => if x = i then a else []) = a := by
  induction xs with
  | nil => exact (List.not_mem_nil used).elim
  | cons x rest ih =>
    obtain ⟨notRest,uniqueRest⟩ := List.nodup_cons.mp once
    by_cases eq : x = i
    · subst x
      have none : (rest.flatMap fun y => if y = i then a else []) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r member
        obtain ⟨j,inRest,entry⟩ := List.mem_flatMap.mp member
        have different : j ≠ i := fun same => notRest (same ▸ inRest)
        exact List.not_mem_nil (by simpa only [ite_eq_right different] using entry)
      simp [List.flatMap_cons,none]
    · have inRest := (List.mem_cons.mp used).resolve_left (fun h => eq h.symm)
      simpa only [List.flatMap_cons,ite_eq_right eq,List.nil_append] using ih uniqueRest inRest

private theorem local_packet {f : CNF Nat} {s : List Nat} {i : Nat} (hi : i < f.length)
    (narrow : s ⊆ privateNames i) (wide : privateNames i ⊆ s) :
    localRows (shifted f) s = packet (layout i) := by
  have outside : (exteriorAt 5 f).filter (TwoTerminal.touches s) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r found
    obtain ⟨hr,touch⟩ := List.mem_filter.mp found
    obtain ⟨l,hl,member⟩ := (touches_iff s r).mp touch
    exact no_private_visible (narrow member) ((exterior_visible 5 f).mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))
  have select (j : Nat) :
      (packet (layout j)).filter (TwoTerminal.touches s) = if j = i then packet (layout i) else [] := by
    by_cases same : j = i
    · subst j
      rw [ite_eq_left rfl]
      apply List.filter_eq_self.mpr
      intro r used
      obtain ⟨l,hl,hv⟩ := packet_hidden_literal used
      exact (touches_iff s r).mpr ⟨l,hl,wide hv⟩
    · rw [ite_eq_right same]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r found
      obtain ⟨hr,touch⟩ := List.mem_filter.mp found
      obtain ⟨l,hl,member⟩ := (touches_iff s r).mp touch
      have both := (packet_vars j).mp (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
      exact same (private_disjoint (narrow member) both).symm
  change ((exteriorAt 5 f ++ ((List.range f.length).map layout).flatMap packet).filter
    (TwoTerminal.touches s)) = packet (layout i)
  rw [List.filter_append,outside,List.nil_append,List.flatMap_map,List.filter_flatMap]
  exact (List.flatMap_congr (fun j _ => select j)).trans
    (one_flat List.nodup_range (List.mem_range.mpr hi))

private theorem boundary_shape {f : CNF Nat} {s : List Nat} {i : Nat}
    (hi : i < f.length) (eq : (TwoPort.task (shifted f) s).1 = packet (layout i)) {v : Nat} :
    v ∈ (TwoPort.task (shifted f) s).2 ↔ v ∈ portNames i := by
  change v ∈ ((TwoPort.task (shifted f) s).1.distinctVars.filter
    (TwoPort.visible (shifted f)).contains) ↔ _
  rw [eq,List.mem_filter,CNF.mem_distinctVars,List.contains_iff_mem,packet_vars,exterior_visible]
  constructor
  · rintro ⟨inSite,external⟩
    rw [names_layout] at inSite
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inSite
    have port := exteriorAt_slots external
    exact List.mem_map_of_mem (show j ∈ portSlots from by
      simpa only [portSlots,List.mem_cons,List.not_mem_nil,or_false] using port)
  · intro h
    obtain ⟨j,inPorts,rfl⟩ := List.mem_map.mp h
    refine ⟨?_,exteriorAt_includes_slots 5 hi ?_⟩
    · rw [names_layout]
      exact List.mem_map_of_mem (by simp)
    · simpa only [portSlots,List.mem_cons,List.not_mem_nil,or_false] using inPorts

private theorem slot_eq {i : Nat} {j k : Fin 7} : slot i j = slot i k ↔ j = k :=
  ⟨fun h => congrArg Prod.snd (@slot_injective (i,j) (i,k) h),fun h => congrArg (slot i) h⟩

theorem task_shape {f : CNF Nat} {s : List Nat} (used : s ∈ TwoPort.parts (shifted f)) :
    ∃ i < f.length, (TwoPort.task (shifted f) s).1 = packet (layout i) ∧
      (TwoPort.task (shifted f) s).2.Perm (portNames i) := by
  obtain ⟨i,hi,narrow,wide⟩ := part_shape used
  have eq : (TwoPort.task (shifted f) s).1 = packet (layout i) := local_packet hi narrow wide
  have unique : (TwoPort.task (shifted f) s).2.Nodup :=
    (CNF.nodup_distinctVars _).filter _
  have uniquePort : (portNames i).Nodup :=
    List.Nodup.map (fun _ _ h => slot_eq.mp h) (by decide +kernel : portSlots.Nodup)
  exact ⟨i,hi,eq,(List.perm_ext_iff_of_nodup unique uniquePort).mpr (fun v => boundary_shape hi eq)⟩

theorem task_projects_to_NAE {f : CNF Nat} {s : List Nat} (used : s ∈ TwoPort.parts (shifted f))
    (a : Nat → Bool) : ∃ i < f.length,
      (TwoPort.Admits (TwoPort.task (shifted f) s) a ↔
        a (slot i 0) ≠ a (slot i 5) ∨ a (slot i 1) ≠ a (slot i 5)) := by
  obtain ⟨i,hi,packetOnly,portsOnly⟩ := task_shape used
  refine ⟨i,hi,?_⟩
  have boundary (v : Nat) : v ∈ (TwoPort.task (shifted f) s).2 ↔ v ∈ [slot i 0,slot i 1,slot i 5] :=
    portsOnly.mem_iff
  constructor
  · rintro ⟨w,same,model⟩
    rw [packetOnly] at model
    have equal : w (slot i 4) = w (slot i 5) :=
      ((Projection.equations_exact _ w).mp ((packet_pairs _ w).mp model).1).1
    have first : w (slot i 0) = a (slot i 0) := same _ ((boundary _).mpr (by simp))
    have other : w (slot i 1) = a (slot i 1) := same _ ((boundary _).mpr (by simp))
    have port : w (slot i 5) = a (slot i 5) := same _ ((boundary _).mpr (by simp))
    simpa only [equal,first,other,port] using packet_necessary model
  · intro allowed
    let w (v : Nat) : Bool :=
      if v = slot i 2 ∨ v = slot i 3 then !(a (slot i 5)) else
        if v = slot i 4 ∨ v = slot i 6 then a (slot i 5) else a v
    have at0 : w (slot i 0) = a (slot i 0) := by simp [w,slot_eq]
    have at1 : w (slot i 1) = a (slot i 1) := by simp [w,slot_eq]
    have at5 : w (slot i 5) = a (slot i 5) := by simp [w,slot_eq]
    refine ⟨w,fun v here => ?_,?_⟩
    · have places := (boundary v).mp here
      simp only [List.mem_cons,List.not_mem_nil,or_false] at places
      rcases places with rfl | rfl | rfl
      · exact at0
      · exact at1
      · exact at5
    · rw [packetOnly]
      apply packet_sufficient
      · simp [w,slot_eq]
      · simp [w,slot_eq]
      · simp [w,slot_eq]
      · simp [w,slot_eq]
      · simpa only [at0,at1,show w (slot i 4) = a (slot i 5) by simp [w,slot_eq]] using allowed

private theorem packet_decides_with_units (i : Nat) (pins : Clause Nat) :
    (Compose.localSolve (TwoPort.withPins (packet (layout i),pins))).isSome = true := by
  let base : CNF Nat := pins.map fun l => [l]
  let k : Core := ((slot i 0,slot i 1,slot i 2),slot i 3)
  let p : Ports := ([slot i 4],[slot i 5],[slot i 6])
  have width : LocalBinary.Binary base := by
    intro r used
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    exact Nat.le_succ 1
  have activePorts : active p = true := rfl
  obtain ⟨b,h,_⟩ := Auto.run_family_decided width k activePorts
  have result := Compose.local_preserves h
  change (Compose.localSolve (source base k p)).isSome = true
  rw [result]
  rfl

theorem task_decided {f : CNF Nat} {s : List Nat} (used : s ∈ TwoPort.parts (shifted f)) :
    (TwoPort.task (shifted f) s).2.length = 3 ∧
      ∀ p : Clause Nat,(Compose.localSolve (TwoPort.withPins ((TwoPort.task (shifted f) s).1,p))).isSome = true := by
  obtain ⟨i,_,rows,ports⟩ := task_shape used
  refine ⟨ports.length_eq,fun p => ?_⟩
  rw [rows]
  exact packet_decides_with_units i p

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.BinaryHeader
