import ResidualFanoRectangleBinaryWiringNative
import ResidualFanoRectangleTwoPortNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.BinaryHeader

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open Projection (packet)
open PhaseJoin.Cofactor
open TwoTerminal (localRows outsideRows touches_iff mem_local mem_outside)
open TwoTerminal.SignedIncidence.Components (atSeed discover_mem catalogue_closed seed_hit seed_catalogued)
open ProjectionWidth.RelativeBorder.Search (fuel)

set_option maxHeartbeats 2400000
set_option maxRecDepth 7700

def privateSlots : List (Fin 7) := [2,3,4,6]
def portSlots : List (Fin 7) := [0,1,5]
def rowSlots : List (List (Fin 7)) :=
  [[4,0,1],[4,2,3],[5,0,2],[5,1,3],[6,0,3],[6,1,2]]

def privateNames (i : Nat) : List Nat := privateSlots.map (slot i)
def portNames (i : Nat) : List Nat := portSlots.map (slot i)

abbrev shifted := encodeAt 5

private theorem complement (j : Fin 7) : j ∈ privateSlots ↔ j ∉ portSlots := by
  fin_cases j <;> decide +kernel

private theorem old_first_row : ([4,0,1] : List (Fin 7)) ∈ rowSlots := by decide +kernel

private theorem row_pattern : ∀ r ∈ rowSlots,r.length = 3 ∧ ∃ j ∈ r,j ∈ privateSlots := by
  decide +kernel

private theorem bridge_rows : ∀ j ∈ privateSlots,∃ r ∈ rowSlots,j ∈ r ∧ (3 : Fin 7) ∈ r := by
  decide +kernel

private theorem all_slots_in_rows : ∀ j ∈ List.finRange 7,∃ r ∈ rowSlots,j ∈ r := by decide +kernel

private theorem packet_view (i : Nat) :
    packet (layout i) = rowSlots.flatMap fun r => signs (r.map (slot i)) := rfl

theorem packet_row {i : Nat} {c : Clause Nat} (picked : c ∈ packet (layout i)) :
    ∃ r ∈ rowSlots,∃ b : Bool, c = r.map (fun j => (slot i j,b)) := by
  rw [packet_view] at picked
  obtain ⟨r,hr,phase⟩ := List.mem_flatMap.mp picked
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at phase
  rcases phase with rfl | rfl
  · exact ⟨r,hr,true,by simp only [List.map_map,Function.comp_def]⟩
  · exact ⟨r,hr,false,by simp only [List.map_map,Function.comp_def]⟩

private theorem packet_positive (i : Nat) {r : List (Fin 7)} (rows : r ∈ rowSlots) :
    r.map (fun j => (slot i j,true)) ∈ packet (layout i) := by
  rw [packet_view]
  exact List.mem_flatMap.mpr ⟨r,rows,by simp [signs,List.map_map,Function.comp_def]⟩

theorem packet_vars (i : Nat) {v : Nat} :
    v ∈ (packet (layout i)).vars ↔ v ∈ names (layout i) := by
  rw [names_layout]
  constructor
  · intro seen
    obtain ⟨c,used,b,found⟩ := CNF.mem_vars.mp seen
    obtain ⟨r,_,k,rfl⟩ := packet_row used
    obtain ⟨j,_,same⟩ := List.mem_map.mp found
    exact List.mem_map.mpr ⟨j,by simp,congrArg Prod.fst same⟩
  · intro seen
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp seen
    obtain ⟨r,hr,hj⟩ := all_slots_in_rows j (by simp)
    exact CNF.mem_vars.mpr ⟨_,packet_positive i hr,true,List.mem_map_of_mem hj⟩

private theorem packet_width {i : Nat} {r : Clause Nat} (used : r ∈ packet (layout i)) :
    r.length = 3 := by
  obtain ⟨p,hp,b,rfl⟩ := packet_row used
  rw [List.length_map]
  exact (row_pattern p hp).1

theorem packet_hidden_literal {i : Nat} {r : Clause Nat} (used : r ∈ packet (layout i)) :
    ∃ l ∈ r,l.1 ∈ privateNames i := by
  obtain ⟨p,hp,b,rfl⟩ := packet_row used
  obtain ⟨j,inRow,internal⟩ := (row_pattern p hp).2
  exact ⟨(slot i j,b),List.mem_map_of_mem inRow,List.mem_map_of_mem internal⟩

private theorem placed {f : CNF Nat} {i : Nat} (hi : i < f.length) : layout i ∈ packets f :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

private theorem from_packet {third : Fin 7} {f : CNF Nat} {i : Nat}
    (hi : i < f.length) {r : Clause Nat} (seen : r ∈ packet (layout i)) : r ∈ encodeAt third f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨layout i,placed hi,seen⟩)

private theorem from_packet_bank {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ Overlap.packetBank (packets f)) : ∃ i < f.length,r ∈ packet (layout i) := by
  obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨i,List.mem_range.mp hi,hr⟩

theorem exterior_visible (third : Fin 7) (f : CNF Nat) {v : Nat} :
    v ∈ TwoPort.visible (encodeAt third f) ↔ v ∈ (exteriorAt third f).vars := by
  have kept : (exteriorAt third f).filter (fun r => decide (r.length = 2)) = exteriorAt third f :=
    List.filter_eq_self.mpr (fun r seen => decide_eq_true (exteriorAt_width third f r seen))
  have removed : (Overlap.packetBank (packets f)).filter (fun r => decide (r.length = 2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r seen
    obtain ⟨inBank,width⟩ := List.mem_filter.mp seen
    obtain ⟨i,_,used⟩ := from_packet_bank inBank
    exact (by decide : (3 : Nat) ≠ 2) ((packet_width used).symm.trans (of_decide_eq_true width))
  unfold TwoPort.visible ScopedParallelProjection.binaryScope encodeAt
  rw [List.filter_append,kept,removed,List.append_nil,CNF.mem_distinctVars]

theorem no_private_visible {f : CNF Nat} {i : Nat} {v : Nat} (used : v ∈ privateNames i) :
    v ∉ TwoPort.visible (shifted f) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
  intro exterior
  have shape := exteriorAt_slots ((exterior_visible 5 f).mp exterior)
  apply (complement j).mp hj
  simpa only [portSlots,List.mem_cons,List.not_mem_nil,or_false] using shape

private theorem packet_var_input {third : Fin 7} {f : CNF Nat} {i : Nat} (hi : i < f.length)
    {v : Nat} (seen : v ∈ (packet (layout i)).vars) : v ∈ (encodeAt third f).vars := by
  obtain ⟨r,used,b,l⟩ := CNF.mem_vars.mp seen
  exact CNF.mem_vars.mpr ⟨r,from_packet hi used,b,l⟩

private theorem private_hidden {f : CNF Nat} {i : Nat} (hi : i < f.length) {v : Nat}
    (seen : v ∈ privateNames i) : v ∈ (TwoPort.hidden (shifted f)).2 := by
  obtain ⟨j,used,rfl⟩ := List.mem_map.mp seen
  have seed : slot i j ∈ names (layout i) := by
    rw [names_layout]
    exact List.mem_map_of_mem (by simp)
  have active : slot i j ∈ (shifted f).distinctVars :=
    CNF.mem_distinctVars.mpr (packet_var_input hi ((packet_vars i).mpr seed))
  exact List.mem_filter.mpr ⟨active,by simp [no_private_visible seen]⟩

private theorem hidden_slot_iff {f : CNF Nat} {i : Nat} (hi : i < f.length) {j : Fin 7} :
    slot i j ∈ (TwoPort.hidden (shifted f)).2 ↔ j ∈ privateSlots := by
  refine ⟨fun h => (complement j).mpr ?_,fun h => private_hidden hi (List.mem_map_of_mem h)⟩
  intro exterior
  have terminal : j = 0 ∨ j = 1 ∨ j = 5 := by
    simpa only [portSlots,List.mem_cons,List.not_mem_nil,or_false] using exterior
  have visible := (exterior_visible 5 f).mpr (exteriorAt_includes_slots 5 hi terminal)
  have hidden := (List.mem_filter.mp h).2
  simp [visible] at hidden

private theorem hidden_origin {f : CNF Nat} {v : Nat} (used : v ∈ (TwoPort.hidden (shifted f)).2) :
    ∃ i < f.length,v ∈ privateNames i := by
  obtain ⟨inFormula,outside⟩ := List.mem_filter.mp used
  obtain ⟨r,hr,pol,l⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp inFormula)
  rcases List.mem_append.mp hr with external | internal
  · have source := (exterior_visible 5 f).mpr (CNF.mem_vars.mpr ⟨r,external,pol,l⟩)
    simp [source] at outside
  · obtain ⟨i,hi,usedPacket⟩ := from_packet_bank internal
    have shape := (packet_vars i).mp (CNF.mem_vars.mpr ⟨r,usedPacket,pol,l⟩)
    rw [names_layout] at shape
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp shape
    exact ⟨i,hi,List.mem_map_of_mem ((hidden_slot_iff hi).mp used)⟩

theorem shifted_header (f : CNF Nat) : TwoPort.header (shifted f) = exteriorAt 5 f := by
  have outer : outsideRows (exteriorAt 5 f) (TwoPort.hidden (shifted f)).2 = exteriorAt 5 f := by
    apply List.filter_eq_self.mpr
    intro r hr
    have stays := (mem_outside (f := exteriorAt 5 f) (inside := (TwoPort.hidden (shifted f)).2)).mpr ⟨hr,?_⟩
    · exact (List.mem_filter.mp stays).2
    · intro l hl hit
      have v := (exterior_visible 5 f).mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
      have no := (List.mem_filter.mp hit).2
      simp [v] at no
  have inner : outsideRows (Overlap.packetBank (packets f)) (TwoPort.hidden (shifted f)).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨bank,off⟩ := mem_outside.mp used
    obtain ⟨i,hi,packetUsed⟩ := from_packet_bank bank
    obtain ⟨l,hl,internal⟩ := packet_hidden_literal packetUsed
    exact off l hl (private_hidden hi internal)
  change outsideRows (exteriorAt 5 f ++ Overlap.packetBank (packets f)) _ = exteriorAt 5 f
  unfold outsideRows at *
  rw [List.filter_append,outer,inner,List.append_nil]

theorem shifted_header_binary (f : CNF Nat) : LocalBinary.Binary (TwoPort.header (shifted f)) := by
  rw [shifted_header]
  exact fun r h => (exteriorAt_width 5 f r h).le

theorem private_disjoint {i j : Nat} {v : Nat} (here : v ∈ privateNames i)
    (also : v ∈ names (layout j)) : i = j := by
  rw [names_layout] at also
  obtain ⟨p,_,left⟩ := List.mem_map.mp here
  obtain ⟨q,_,right⟩ := List.mem_map.mp also
  exact congrArg Prod.fst (@slot_injective (i,p) (j,q) (left.trans right.symm))

private theorem private_closed {f : CNF Nat} {i : Nat} (hi : i < f.length) :
    Blocks.Closed (TwoPort.hidden (shifted f)) (privateNames i) := by
  intro r localRow l hl available
  obtain ⟨source,w,hw,internal⟩ := mem_local.mp localRow
  rcases List.mem_append.mp source with exterior | interior
  · have v := (exterior_visible 5 f).mpr (CNF.mem_vars.mpr ⟨r,exterior,w.2,hw⟩)
    exact (no_private_visible internal v).elim
  · obtain ⟨j,_,used⟩ := from_packet_bank interior
    have agrees : i = j := private_disjoint internal
      ((packet_vars j).mp (CNF.mem_vars.mpr ⟨r,used,w.2,hw⟩))
    subst j
    have v := (packet_vars i).mp (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)
    rw [names_layout] at v
    obtain ⟨k,_,same⟩ := List.mem_map.mp v
    rw [← same] at available ⊢
    exact List.mem_map_of_mem ((hidden_slot_iff hi).mp available)

private theorem confined {f : CNF Nat} {i : Nat} (hi : i < f.length) {v : Nat}
    (live : v ∈ Blocks.active (TwoPort.hidden (shifted f))) (source : v ∈ privateNames i) :
    Blocks.offer (fuel (TwoPort.hidden (shifted f))) (TwoPort.hidden (shifted f)) v ⊆ privateNames i := by
  let q := TwoPort.hidden (shifted f)
  have traces (n : Nat) : Blocks.reach n q v ⊆ privateNames i := by
    induction n with
    | zero => intro x hx; exact (List.mem_singleton.mp hx).symm ▸ source
    | succ n ih =>
      intro x hx
      rw [Blocks.reach_succ] at hx
      obtain ⟨liveX,old | edge⟩ := Blocks.mem_grow.mp hx
      · exact ih old
      · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp edge)
        obtain ⟨inF,l,hl,reached⟩ := mem_local.mp hr
        exact private_closed hi r (mem_local.mpr ⟨inF,l,hl,ih reached⟩) (x,b) lit (Blocks.mem_active.mp liveX).2
  exact fun x hx => traces (fuel q) ((Blocks.offer_mem live).mp hx)

private theorem close_triangle {f : CNF Nat} {s : List Nat} (hs : s ∈ TwoPort.parts (shifted f))
    {i : Nat} (hi : i < f.length) {r : List (Fin 7)} (hr : r ∈ rowSlots)
    {j k : Fin 7} (hj : j ∈ r) (hk : k ∈ r) (hiddenK : k ∈ privateSlots) (inPart : slot i j ∈ s) :
    slot i k ∈ s := by
  let c := r.map (fun t => (slot i t,true))
  have listed : c ∈ shifted f := from_packet hi (packet_positive i hr)
  have seen : c ∈ localRows (shifted f) s := mem_local.mpr ⟨listed,(slot i j,true),List.mem_map_of_mem hj,inPart⟩
  exact catalogue_closed (discover_mem.mp hs) c seen (slot i k,true) (List.mem_map_of_mem hk)
    (private_hidden hi (List.mem_map_of_mem hiddenK))

theorem part_shape {f : CNF Nat} {s : List Nat} (used : s ∈ TwoPort.parts (shifted f)) :
    ∃ i < f.length,s ⊆ privateNames i ∧ privateNames i ⊆ s := by
  obtain ⟨v,live,same⟩ := Blocks.block_cases (discover_mem.mp used)
  obtain ⟨i,hi,which⟩ := hidden_origin (Blocks.mem_active.mp live).2
  have seed : v ∈ s := same ▸ seed_hit live
  refine ⟨i,hi,by rw [← same]; exact confined hi live which,?_⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp which
  obtain ⟨row,hr,jIn,centerIn⟩ := bridge_rows j hj
  have center : slot i 3 ∈ s := close_triangle used hi hr jIn centerIn (by decide +kernel) seed
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  obtain ⟨row,hr,kIn,centerIn⟩ := bridge_rows k hk
  exact close_triangle used hi hr centerIn kIn hk center

theorem each_packet_discovered {f : CNF Nat} {i : Nat} (hi : i < f.length) :
    ∃ s ∈ TwoPort.parts (shifted f),s ⊆ privateNames i ∧ privateNames i ⊆ s := by
  have internal : slot i 2 ∈ privateNames i := List.mem_map_of_mem (by decide +kernel)
  have hidden := private_hidden hi internal
  have live : slot i 2 ∈ Blocks.active (TwoPort.hidden (shifted f)) :=
    Blocks.mem_active.mpr ⟨(List.mem_filter.mp hidden).1,hidden⟩
  let s := atSeed (TwoPort.hidden (shifted f)) (slot i 2)
  have used : s ∈ TwoPort.parts (shifted f) := discover_mem.mpr (seed_catalogued live)
  obtain ⟨j,_,narrow,wide⟩ := part_shape used
  obtain ⟨k,_,eq⟩ := List.mem_map.mp (narrow (seed_hit live))
  have same : j = i := congrArg Prod.fst (@slot_injective (j,k) (i,2) eq)
  subst j
  exact ⟨s,used,narrow,wide⟩

theorem old_header_contains_wide {f : CNF Nat} (nonempty : 0 < f.length) :
    ∃ r ∈ TwoPort.header (encode f),r.length = 3 := by
  let c : Clause Nat := ([4,0,1] : List (Fin 7)).map (fun j => (slot 0 j,true))
  have positive := packet_positive 0 old_first_row
  have inRaw : c ∈ encode f := from_packet nonempty positive
  refine ⟨c,mem_outside.mpr ⟨inRaw,?_⟩,rfl⟩
  intro l used hidden
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
  have terminal : j = 0 ∨ j = 1 ∨ j = 4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> simp
  have visible := (exterior_visible 4 f).mpr (exteriorAt_includes_slots 4 nonempty terminal)
  have off := (List.mem_filter.mp hidden).2
  exact (show slot 0 j ∉ TwoPort.visible (encode f) from by simpa using off) visible

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.BinaryHeader
