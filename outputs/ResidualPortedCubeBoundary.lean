import ResidualPortedCubeTable
import ResidualSemanticSupportForcedFloodNative

namespace CanonicalResidual.PortedCube

open Cslib.Logic.PL Finset
open PortedLinearPadding (home address block block_mem block_var var_origin private_owner)
open TwoTerminal (Ends Names Closed localRows outsideRows mem_local mem_outside flood)
open SemanticSupport

def pad (f : CNF Nat) : CNF Nat := PortedLinearPadding.pad 32 table f

theorem clause_count (f : CNF Nat) : (pad f).length = f.length + 36 * f.numVars := by
  have blockSize (v : Nat) : (block 32 table v).length = 36 := by
    simpa [block,CNF.relabel] using table_size
  have added : (f.distinctVars.flatMap (block 32 table)).length = 36 * f.numVars := by
    simp [List.length_flatMap,blockSize,List.map_const',CNF.length_distinctVars,Nat.mul_comm]
  simp [pad,PortedLinearPadding.pad,CNF.relabel,added]

theorem pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool, w ∘ home 32 = a ∧ (pad f).eval w = true) ↔ f.eval a = true :=
  PortedLinearPadding.pointwise template model root_phase phase_model f a

theorem sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨w ∘ home 32,(pointwise f _).mp ⟨w,rfl,ok⟩⟩
  · rintro ⟨a,ok⟩
    obtain ⟨w,_,hw⟩ := (pointwise f a).mpr ok
    exact ⟨w,hw⟩

theorem closed_inside_card {f : CNF Nat} {border seed : Nat} {inside : Names}
    (live : seed ∈ (pad f).vars) (hit : seed ∈ inside) (off : border ∉ inside)
    (closed : Closed (pad f) (border,border) inside) : 26 ≤ inside.toFinset.card := by
  obtain ⟨root,hroot,start,hstart,rfl⟩ := var_origin template live
  have hs := table_range hstart
  have hole : ∃ d < 27, start ≠ d ∧ ∀ q < 27, q ≠ d → address 32 root q ≠ border := by
    by_cases existsAt : ∃ d < 27, address 32 root d = border
    · obtain ⟨d,hd,eq⟩ := existsAt
      refine ⟨d,hd,fun h => off (by simpa only [h,eq] using hit),?_⟩
      intro q _ ne same
      exact ne (Nat.add_left_cancel (same.trans eq.symm))
    · let d := if start = 0 then 1 else 0
      have hd : d < 27 := by by_cases h : start = 0 <;> simp [d,h]
      have different : start ≠ d := by by_cases h : start = 0 <;> simp [d,h]
      exact ⟨d,hd,different,fun q hq _ eq => existsAt ⟨q,hq,eq⟩⟩
  obtain ⟨d,hd,ne,avoid⟩ := hole
  have border_safe {v : Nat} (vne : v ≠ d) (used : v ∈ table.vars) :
      address 32 root v ≠ border := avoid v (table_range used) vne
  have spread (v w : Nat) (_ : v ≠ d) (wOff : w ≠ d) (link : Linked v w)
      (initial : address 32 root v ∈ inside) : address 32 root w ∈ inside := by
    obtain ⟨r,hr,b,c,hv,hw⟩ := link
    have row := block_mem (stride := 32) hroot hr
    have first : (address 32 root v,b) ∈ r.relabel (address 32 root) := List.mem_map_of_mem hv
    have second : (address 32 root w,c) ∈ r.relabel (address 32 root) := List.mem_map_of_mem hw
    have localHit := mem_local.mpr ⟨row,(address 32 root v,b),first,initial⟩
    have used : w ∈ table.vars := CNF.mem_vars.mpr ⟨r,hr,c,hw⟩
    exact (closed _ localHit _ second).resolve_right (fun bad => bad.elim
      (border_safe wOff used) (border_safe wOff used))
  have all := connected_away hd hs ne hit spread
  let remaining := (Finset.range 27).erase d
  have subset : remaining.image (address 32 root) ⊆ inside.toFinset := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨different,range⟩ := Finset.mem_erase.mp hv
    exact List.mem_toFinset.mpr (all v (Finset.mem_range.mp range) different)
  have injective : Function.Injective (address 32 root) := fun _ _ eq => Nat.add_left_cancel eq
  have count := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ injective,
    show remaining.card = 26 from by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hd),Finset.card_range]] at count
  exact count

private theorem flood_keeps_seed (f : CNF Nat) (pair : Ends) (fuel : Nat)
    (active : pair.2 ∈ f.distinctVars) : pair.2 ∈ flood fuel f (pair.1,pair.1) pair.2 := by
  let grow := TwoTerminal.grow f (pair.1,pair.1)
  have keep (n : Nat) : pair.2 ∈ grow^[n] [pair.2] ∧ grow^[n] [pair.2] ⊆ f.distinctVars := by
    induction n with
    | zero => exact ⟨by simp,by simpa using active⟩
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨TwoTerminal.grow_keeps ih.2 ih.1,TwoTerminal.grow_active ..⟩
  exact (keep fuel).1

theorem layout_refuses {k : Nat} (small : k ≤ 25) (f : CNF Nat) (p : Ends)
    (active : p.2 ∈ (pad f).distinctVars) :
    NeutralFlood.layout k (pad f) p.1 (flood k (pad f) (p.1,p.1) p.2) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have fit := (NeutralFlood.layout_iff ..).mp ready
  have cardinal := closed_inside_card (CNF.mem_distinctVars.mp active)
    (flood_keeps_seed (pad f) p k active) fit.2.1 fit.2.2.2
  have lower := cardinal.trans (List.toFinset_card_le _)
  have upper := fit.2.2.1
  omega

private theorem pair_seed {f : CNF Nat} {p : Ends}
    (listed : p ∈ TwoTerminal.endpointPairs f.distinctVars) : p.2 ∈ f.distinctVars := by
  obtain ⟨_,_,item⟩ := List.mem_flatMap.mp listed
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp item
  exact (congrArg Prod.snd eq) ▸ ha

theorem neutral_fixed {k : Nat} (small : k ≤ 25) (f : CNF Nat) :
    NeutralFlood.prepare k (pad f) = pad f := by
  have empty : NeutralFlood.removed k (pad f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨ns,hs,hit⟩ := List.mem_flatten.mp hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    have layout := layout_refuses small f p (pair_seed hp)
    simp [NeutralFlood.offer,NeutralFlood.passes,layout] at hit
  simp [NeutralFlood.prepare,empty,outsideRows,TwoTerminal.touches]

theorem forced_fixed {k : Nat} (small : k ≤ 25) (f : CNF Nat) :
    ForcedFlood.prepare k (pad f) = pad f := by
  have blank : ∀ q ∈ ForcedFlood.plans k (pad f), q = ([],[]) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    simp [ForcedFlood.offer,ForcedFlood.profile,layout_refuses small f p (pair_seed hp)]
  have guards : ForcedFlood.guards (ForcedFlood.plans k (pad f)) = [] := by
    have zero : ((ForcedFlood.plans k (pad f)).flatMap Prod.snd) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp hr
      simp [blank q hq] at hit
    simp [ForcedFlood.guards,zero]
  have regions : (ForcedFlood.regions (CNF.distinctVars ([] : CNF Nat))
      (ForcedFlood.plans k (pad f))).flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨ns,hs,seen⟩ := List.mem_flatten.mp hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    simp [blank q (List.mem_filter.mp hq).1] at seen
  unfold ForcedFlood.prepare ForcedFlood.finish
  rw [guards]
  dsimp only
  rw [regions,List.append_nil]
  simp [outsideRows,TwoTerminal.touches]

end CanonicalResidual.PortedCube
