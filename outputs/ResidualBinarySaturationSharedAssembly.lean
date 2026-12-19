
import ResidualScopeGuardStarTriangleFreeSharedGeometry
import ResidualBinarySaturationConnectedPad
import ResidualChainMatchingLayoutView

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original Indexed)
open Encoding (Site sites site_mem core copy key link guard reads)
open Encoding.SharedPads (assemble sharedLink sharedPort baseLink)
open Padding (Gadget pad freshName)
open RelationalPorts (Lit moved move_mem pull_mem copy_injective_on copy_ne_pad original_ne_copy original_ne_pad)
open SemanticSupport.ParityCatalog (RowsInto)
open ChainMatching.Layout (Arranged)

set_option maxHeartbeats 1450000

abbrev Presented (g : Gadget) (paint : Site → Nat) (f raw : CNF Nat) (cs : List Nat) (name : Nat → Nat) :=
  RowsInto raw ((assemble g paint f cs).relabel name) ∧ RowsInto ((assemble g paint f cs).relabel name) raw

theorem presents {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat} {name : Nat → Nat}
    (view : Arranged raw ((assemble g paint f cs).relabel name)) : Presented g paint f raw cs name :=
  ⟨fun _ use => ChainMatching.Layout.row_forward view use,fun _ use => by
    obtain ⟨r,hr,perm⟩ := ChainMatching.Layout.row_back view use
    exact ⟨r,hr,perm.symm⟩⟩

theorem old_assemble (g : Gadget) (f : CNF Nat) :
    Encoding.encode g f = assemble g key f ((sites f).map key) := by
  simp [Encoding.encode,Encoding.skeleton,link,Encoding.guard,assemble,
    sharedLink,baseLink,sharedPort,List.flatMap_map]

theorem raw_row {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat} {name : Nat → Nat}
    (view : Presented g paint f raw cs name) {r : Clause Nat} (hr : r ∈ assemble g paint f cs) :
    ∃ q ∈ raw, q.Perm (r.relabel name) := by
  obtain ⟨q,hq,perm⟩ := view.2 _ (List.mem_map_of_mem hr)
  exact ⟨q,hq,perm.symm⟩

theorem image_row {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat} {name : Nat → Nat}
    (view : Presented g paint f raw cs name) {q : Clause Nat} (hq : q ∈ raw) :
    ∃ r ∈ assemble g paint f cs, q.Perm (r.relabel name) := by
  obtain ⟨p,hp,perm⟩ := view.1 _ hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨r,hr,perm⟩

theorem core_mem {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {cs : List Nat}
    {p : Indexed} (hp : p ∈ f.zipIdx) : core p ∈ assemble g paint f cs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))

theorem wire_mem {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {cs : List Nat}
    {s : Site} (hs : s ∈ sites f) : sharedLink g paint s ∈ assemble g paint f cs :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs))

theorem pad_mem {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {cs : List Nat}
    {c : Nat} (hc : c ∈ cs) {r : Clause Nat} (hr : r ∈ pad g c) :
    r ∈ assemble g paint f cs := List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hr⟩)

inductive Origin (g : Gadget) (paint : Site → Nat) (f : CNF Nat) (cs : List Nat) : Clause Nat → Prop
  | hub {p : Indexed} : p ∈ f.zipIdx → Origin g paint f cs (core p)
  | wire {s : Site} : s ∈ sites f → Origin g paint f cs (sharedLink g paint s)
  | pocket {c : Nat} {r : Clause Nat} : c ∈ cs → r ∈ pad g c → Origin g paint f cs r

theorem origin {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {cs : List Nat}
    {r : Clause Nat} (hr : r ∈ assemble g paint f cs) : Origin g paint f cs r := by
  rcases List.mem_append.mp hr with frame | pads
  · rcases List.mem_append.mp frame with main | wires
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp main
      exact .hub hp
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp wires
      exact .wire hs
  · obtain ⟨c,hc,inside⟩ := List.mem_flatMap.mp pads
    exact .pocket hc inside

abbrev atPad (g : Gadget) (name : Nat → Nat) (c : Nat) := name ∘ freshName g c
abbrev atPort (g : Gadget) (name : Nat → Nat) (c : Nat) := atPad g name c g.port.1
abbrev padNames (g : Gadget) (name : Nat → Nat) (c : Nat) := g.formula.distinctVars.map (atPad g name c)

theorem pad_lit {g : Gadget} {c : Nat} {r : Clause Nat} (hr : r ∈ pad g c) {l : Lit}
    (hl : l ∈ r) (name : Nat → Nat) : name l.1 ∈ padNames g name c := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  exact List.mem_map_of_mem (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨q,hq,t.2,by cases t; exact ht⟩))

theorem copy_not_pad {g : Gadget} {c : Nat} {r : Clause Nat} (hr : r ∈ pad g c)
    (s : Site) (b : Bool) : (copy s,b) ∉ r := by
  intro h
  obtain ⟨x,_,eq⟩ := Padding.pad_names hr (support_mem.mpr ⟨(copy s,b),h,rfl⟩)
  exact copy_ne_pad g s c x eq

theorem original_not_pad {g : Gadget} {c : Nat} {r : Clause Nat} (hr : r ∈ pad g c)
    (v : Nat) (b : Bool) : (original v,b) ∉ r := by
  intro h
  obtain ⟨x,_,eq⟩ := Padding.pad_names hr (support_mem.mpr ⟨(original v,b),h,rfl⟩)
  exact original_ne_pad g v c x eq

theorem negative_owner {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} (inj : Function.Injective name) (view : Presented g paint f raw cs name)
    {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (hr : r ∈ raw) (used : (name (copy s),false) ∈ r) :
    r.Perm ((sharedLink g paint s).relabel name) := by
  obtain ⟨q,hq,perm⟩ := image_row view hr
  have seen : (copy s,false) ∈ q := pull_mem inj perm used
  cases origin hq with
  | hub => simp [core] at seen
  | @wire t ht =>
    simp only [sharedLink,baseLink,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h
    · have eq := copy_injective_on hs ht (congrArg Prod.fst h)
      rwa [eq]
    · exact (original_ne_copy _ _ (congrArg Prod.fst h).symm).elim
    · exact (copy_ne_pad g _ _ _ (congrArg Prod.fst h)).elim
  | @pocket c r hc hp => exact (copy_not_pad hp s false seen).elim

end CanonicalResidual.LocalBinary.SharedAssembly
