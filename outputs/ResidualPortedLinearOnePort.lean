import ResidualPortedLinearPadding
import ResidualSemanticSupportForcedFloodNative

/-! A closed one-port region must contain a surviving connected block. -/
namespace CanonicalResidual.PortedLinearPadding.OnePort

open Cslib.Logic.PL Finset TwoTerminal SemanticSupport

def Linked (table : CNF Nat) (v w : Nat) : Prop :=
  ∃ r ∈ table, ∃ b c : Bool, (v,b) ∈ r ∧ (w,c) ∈ r

def ConnectedAway (table : CNF Nat) : Prop :=
  ∀ (hole seed : Nat), seed ∈ table.vars → seed ≠ hole →
    ∀ pick : Nat → Prop, pick seed →
      (∀ v w, v ≠ hole → w ≠ hole → Linked table v w → pick v → pick w) →
      ∀ w ∈ table.vars, w ≠ hole → pick w

structure Block where
  stride : Nat
  rows : CNF Nat
  shape : Template stride rows
  vertices : Finset Nat
  mem_vertices : ∀ v, v ∈ vertices ↔ v ∈ rows.vars
  connected : ConnectedAway rows
  model : Bool → Nat → Bool
  root_phase : ∀ b, model b 0 = b
  phase_model : ∀ b, rows.eval (model b) = true

def image (g : Block) (f : CNF Nat) := pad g.stride g.rows f
def capacity (g : Block) : Nat := g.vertices.card - 1

theorem pointwise (g : Block) (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool, w ∘ home g.stride = a ∧ (image g f).eval w = true) ↔ f.eval a = true :=
  PortedLinearPadding.pointwise g.shape g.model g.root_phase g.phase_model f a

theorem sat (g : Block) (f : CNF Nat) : (image g f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨w ∘ home g.stride,(pointwise g f _).mp ⟨w,rfl,ok⟩⟩
  · rintro ⟨a,ok⟩
    obtain ⟨w,_,holds⟩ := (pointwise g f _).mpr ok
    exact ⟨w,holds⟩

theorem closed_inside_card (g : Block) {f : CNF Nat} {border seed : Nat} {inside : Names}
    (live : seed ∈ (image g f).vars) (hit : seed ∈ inside) (off : border ∉ inside)
    (closed : Closed (image g f) (border,border) inside) : capacity g ≤ inside.toFinset.card := by
  obtain ⟨root,hroot,start,hstart,rfl⟩ := var_origin g.shape live
  have injective : Function.Injective (address g.stride root) := fun _ _ eq => Nat.add_left_cancel eq
  have hole : ∃ d, start ≠ d ∧
      ∀ w ∈ g.rows.vars, w ≠ d → address g.stride root w ≠ border := by
    by_cases hit : ∃ d ∈ g.rows.vars, address g.stride root d = border
    · obtain ⟨d,_,eq⟩ := hit
      refine ⟨d,fun h => off (by simpa only [h,eq] using ‹address g.stride root start ∈ inside›),?_⟩
      exact fun w _ ne same => ne (injective (same.trans eq.symm))
    · exact ⟨g.stride,ne_of_lt (g.shape.range start hstart),fun w hw _ eq => hit ⟨w,hw,eq⟩⟩
  obtain ⟨d,different,survives⟩ := hole
  have spread (v w : Nat) (_ : v ≠ d) (away : w ≠ d) (edge : Linked g.rows v w)
      (startHit : address g.stride root v ∈ inside) : address g.stride root w ∈ inside := by
    obtain ⟨r,hr,b,c,hv,hw⟩ := edge
    let name := address g.stride root
    have first : (name v,b) ∈ r.relabel name := List.mem_map_of_mem hv
    have second : (name w,c) ∈ r.relabel name := List.mem_map_of_mem hw
    have row : r.relabel name ∈ image g f := block_mem hroot hr
    have localHit := mem_local.mpr ⟨row,(name v,b),first,startHit⟩
    have no := survives w (CNF.mem_vars.mpr ⟨r,hr,c,hw⟩) away
    exact (closed _ localHit _ second).resolve_right (fun bad => bad.elim no no)
  have all := g.connected d start hstart different (fun v => address g.stride root v ∈ inside) hit spread
  have sub : (g.vertices.erase d).image (address g.stride root) ⊆ inside.toFinset := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨apart,used⟩ := Finset.mem_erase.mp hv
    exact List.mem_toFinset.mpr (all v ((g.mem_vertices _).mp used) apart)
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective] at size
  by_cases same : d ∈ g.vertices
  · rwa [Finset.card_erase_of_mem same] at size
  · rw [Finset.erase_eq_of_notMem same] at size
    exact (Nat.sub_le ..).trans size

private theorem flood_keeps_seed (f : CNF Nat) (p : Ends) (k : Nat)
    (live : p.2 ∈ f.distinctVars) : p.2 ∈ flood k f (p.1,p.1) p.2 := by
  let step := grow f (p.1,p.1)
  have keep (n : Nat) : p.2 ∈ step^[n] [p.2] ∧ step^[n] [p.2] ⊆ f.distinctVars := by
    induction n with
    | zero => exact ⟨by simp,by simpa using live⟩
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨grow_keeps ih.2 ih.1,grow_active ..⟩
  exact (keep k).1

theorem layout_refuses (g : Block) {k : Nat} (small : k < capacity g) (f : CNF Nat) (p : Ends)
    (live : p.2 ∈ (image g f).distinctVars) :
    NeutralFlood.layout k (image g f) p.1 (flood k (image g f) (p.1,p.1) p.2) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have fit := (NeutralFlood.layout_iff ..).mp ready
  have card := closed_inside_card g (CNF.mem_distinctVars.mp live)
    (flood_keeps_seed (image g f) p k live) fit.2.1 fit.2.2.2
  have bound := card.trans ((List.toFinset_card_le _).trans fit.2.2.1)
  exact (not_le_of_gt small) bound

private theorem pair_seed {f : CNF Nat} {p : Ends}
    (listed : p ∈ endpointPairs f.distinctVars) : p.2 ∈ f.distinctVars := by
  obtain ⟨_,_,item⟩ := List.mem_flatMap.mp listed
  obtain ⟨_,ha,eq⟩ := List.mem_map.mp item
  exact (congrArg Prod.snd eq) ▸ ha

theorem neutral_fixed (g : Block) {k : Nat} (small : k < capacity g) (f : CNF Nat) :
    NeutralFlood.prepare k (image g f) = image g f := by
  have empty : NeutralFlood.removed k (image g f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨_,hs,hit⟩ := List.mem_flatten.mp hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    have layout := layout_refuses g small f p (pair_seed hp)
    simp [NeutralFlood.offer,NeutralFlood.passes,layout] at hit
  simp [NeutralFlood.prepare,empty,outsideRows,touches]

theorem forced_fixed (g : Block) {k : Nat} (small : k < capacity g) (f : CNF Nat) :
    ForcedFlood.prepare k (image g f) = image g f := by
  have blank : ∀ q ∈ ForcedFlood.plans k (image g f), q = ([],[]) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    simp [ForcedFlood.offer,ForcedFlood.profile,layout_refuses g small f p (pair_seed hp)]
  have guards : ForcedFlood.guards (ForcedFlood.plans k (image g f)) = [] := by
    have zero : ((ForcedFlood.plans k (image g f)).flatMap Prod.snd) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp hr
      simp [blank q hq] at hit
    simp [ForcedFlood.guards,zero]
  have regions : (ForcedFlood.regions (CNF.distinctVars ([] : CNF Nat))
      (ForcedFlood.plans k (image g f))).flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨_,hs,seen⟩ := List.mem_flatten.mp hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    simp [blank q (List.mem_filter.mp hq).1] at seen
  unfold ForcedFlood.prepare ForcedFlood.finish
  rw [guards]
  dsimp only
  rw [regions,List.append_nil]
  simp [outsideRows,touches]

end CanonicalResidual.PortedLinearPadding.OnePort
