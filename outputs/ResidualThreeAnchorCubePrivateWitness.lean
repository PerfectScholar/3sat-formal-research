import ResidualSemanticSupportPrivateWitness
import ResidualThreeAnchorCubeBarrier
import ResidualUniformAutarkyAttachment

namespace CanonicalResidual.ThreeAnchorCube

open Cslib.Logic.PL
open SemanticSupport
open SemanticSupport.ParityCatalog (RowsInto)
open PortedLinearPadding (address home)
open TwoTerminal (Names localRows mem_local mem_outside)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

private def contacts (n root : Nat) : Names := [0,5,7].map (address (stride n) root)

private def wire (n root i k : Nat) : Nat := address (stride n) root (place i k)

private def privateNames (n root i : Nat) : Names :=
  ((List.range 27).filter fun k => decide (k ∉ ports)).map (wire n root i)

private theorem mem_contacts {n root v : Nat} :
    v ∈ contacts n root ↔ ∃ k ∈ ports,address (stride n) root k = v := by
  simp only [contacts,List.mem_map]
  apply exists_congr
  intro k
  simp [ports]

private theorem mem_private {n root i v : Nat} :
    v ∈ privateNames n root i ↔ ∃ k < 27,k ∉ ports ∧ wire n root i k = v := by
  simp [privateNames,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

private theorem points (n root i : Nat) : Function.Injective (wire n root i) :=
  fun _ _ eq => place_inj i (Nat.add_left_cancel eq)

private theorem place_off {i k : Nat} (off : k ∉ ports) : place i k ∉ ports := by
  intro tag
  have eq := place_inj i (place_fixed i tag)
  exact off (eq ▸ tag)

private theorem not_contact {n root i : Nat} {v : Nat} (inside : v ∈ privateNames n root i) :
    v ∉ contacts n root := by
  intro on
  obtain ⟨k,_,off,rfl⟩ := mem_private.mp inside
  obtain ⟨q,tag,eq⟩ := mem_contacts.mp on
  have same : q = place i k := Nat.add_left_cancel eq
  exact place_off off (same ▸ tag)

private theorem copy_owner {n root i : Nat} {f : CNF Nat} (positive : 0 < n) (hi : i < n)
    {r : Clause Nat} (hr : r ∈ localRows (image n f) (privateNames n root i)) :
    ∃ q ∈ PortedCube.table,r = (q.relabel (place i)).relabel (address (stride n) root) := by
  obtain ⟨inF,⟨v,b⟩,hl,active⟩ := mem_local.mp hr
  obtain ⟨k,hk,off,rfl⟩ := mem_private.mp active
  have nonzero : place i k ≠ 0 := fun eq => place_off off (eq.symm ▸ (by decide : 0 ∈ ports))
  obtain ⟨s,hs,eq⟩ := PortedLinearPadding.private_owner (shape_template positive)
    (live hi hk) nonzero inF hl
  rw [eq] at hl
  obtain ⟨⟨x,c⟩,inTable,same⟩ := List.mem_map.mp hl
  have sameName : x = place i k := Nat.add_left_cancel (congrArg (fun l : Literal Nat => l.1) same)
  subst x
  obtain ⟨j,_,inCopy⟩ := List.mem_flatMap.mp hs
  obtain ⟨q,hq,relabel⟩ := List.mem_map.mp inCopy
  rw [← relabel] at inTable
  obtain ⟨⟨p,d⟩,localLit,same⟩ := List.mem_map.mp inTable
  have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,d,localLit⟩)
  have sameAddress : place j p = place i k := congrArg (fun l : Literal Nat => l.1) same
  have sameCopy : j = i := by
    by_contra apart
    have anchor := common_port apart small hk sameAddress
    exact place_off off (sameAddress ▸ anchor)
  subst j
  exact ⟨q,hq,eq.trans (congrArg (Clause.relabel (address (stride n) root)) relabel.symm)⟩

private theorem local_closed {n root i : Nat} {f : CNF Nat} (positive : 0 < n) (hi : i < n) :
    PrivateWitness.Closed (image n f) (contacts n root) (privateNames n root i) := by
  intro r hr l hl
  obtain ⟨q,hq,rfl⟩ := copy_owner positive hi hr
  obtain ⟨l,h,rfl⟩ := List.mem_map.mp hl
  obtain ⟨⟨k,b⟩,inQ,rfl⟩ := List.mem_map.mp h
  have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,b,inQ⟩)
  by_cases tag : k ∈ ports
  · exact Or.inr (mem_contacts.mpr ⟨k,tag,by simp [place_fixed _ tag]⟩)
  · exact Or.inl (mem_private.mpr ⟨k,small,tag,rfl⟩)

private theorem local_pays {n root i : Nat} {f : CNF Nat} (positive : 0 < n) (hi : i < n) :
    PrivateWitness.Pays (image n f) (privateNames n root i) := by
  classical
  let w (x : Nat) := PortedCube.model false (Function.invFun (wire n root i) x)
  refine ⟨w,?_⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := copy_owner positive hi hr
  obtain ⟨⟨k,b⟩,hl,off,yes⟩ := always_private_literal hq
  have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,b,hl⟩)
  have named : (wire n root i k,b) ∈ (q.relabel (place i)).relabel (address (stride n) root) :=
    List.mem_map_of_mem (f := Prod.map (address (stride n) root) id)
      (List.mem_map_of_mem (f := Prod.map (place i) id) hl)
  refine ⟨(wire n root i k,b),named,mem_private.mpr ⟨k,small,off,rfl⟩,?_⟩
  change PortedCube.model false (Function.invFun (wire n root i) (wire n root i k)) = b
  rwa [Function.leftInverse_invFun (points n root i) k]

private theorem local_transport {name : Nat → Nat} (inj : Function.Injective name)
    {f g : CNF Nat} (out : RowsInto g (f.relabel name)) {inside : Names} {r : Clause Nat}
    (hit : r ∈ localRows g (inside.map name)) :
    ∃ q ∈ localRows f inside,r.Perm (q.relabel name) := by
  obtain ⟨inG,l,hl,win⟩ := mem_local.mp hit
  obtain ⟨rel,inRel,perm⟩ := out r inG
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inRel
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  obtain ⟨v,hv,same⟩ := List.mem_map.mp win
  have together := congrArg (fun x : Literal Nat => x.1) eq
  have source : v = s.1 := inj (same.trans together.symm)
  exact ⟨q,mem_local.mpr ⟨hq,s,hs,source ▸ hv⟩,perm⟩

theorem closed_transport {name : Nat → Nat} (inj : Function.Injective name)
    {f g : CNF Nat} (out : RowsInto g (f.relabel name)) {border inside : Names}
    (closed : PrivateWitness.Closed f border inside) :
    PrivateWitness.Closed g (border.map name) (inside.map name) := by
  intro r hr l hl
  obtain ⟨q,hq,perm⟩ := local_transport inj out hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  exact (closed q hq s hs).imp (List.mem_map_of_mem) (List.mem_map_of_mem)

theorem pays_transport {name : Nat → Nat} (inj : Function.Injective name)
    {f g : CNF Nat} (out : RowsInto g (f.relabel name)) {inside : Names}
    (paid : PrivateWitness.Pays f inside) : PrivateWitness.Pays g (inside.map name) := by
  classical
  obtain ⟨a,works⟩ := paid
  let w (v : Nat) := a (Function.invFun name v)
  refine ⟨w,?_⟩
  intro r hr
  obtain ⟨q,hq,perm⟩ := local_transport inj out hr
  obtain ⟨l,hl,on,yes⟩ := works q hq
  refine ⟨(name l.1,l.2),perm.mem_iff.mpr (List.mem_map_of_mem (f := Prod.map name id) hl),
    List.mem_map_of_mem on,?_⟩
  change a (Function.invFun name (name l.1)) = l.2
  rwa [Function.leftInverse_invFun inj l.1]

private theorem live_transport {name : Nat → Nat} {f g : CNF Nat}
    (incoming : RowsInto (f.relabel name) g) {v : Nat} (live : v ∈ f.distinctVars) :
    name v ∈ g.distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  obtain ⟨q,hq,perm⟩ := incoming _ (List.mem_map_of_mem (f := Clause.relabel name) hr)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,
    perm.mem_iff.mp (List.mem_map_of_mem (f := Prod.map name id) hl)⟩)

theorem every_private_removed {n root i k : Nat} {f g : CNF Nat} (positive : 0 < n) (hi : i < n)
    (rootLive : root ∈ f.distinctVars) (small : k < 27) (off : k ∉ ports)
    {name : Nat → Nat} (inj : Function.Injective name) (incoming : RowsInto ((image n f).relabel name) g)
    (out : RowsInto g ((image n f).relabel name)) :
    name (wire n root i k) ∈ PrivateWitness.removed 3 24 g := by
  apply PrivateWitness.removed_contains (border := (contacts n root).map name)
    (inside := (privateNames n root i).map name)
  · intro v used
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    obtain ⟨j,tag,rfl⟩ := mem_contacts.mp ha
    exact live_transport incoming (CNF.mem_distinctVars.mpr
      (PortedLinearPadding.block_var rootLive (live_port positive tag)))
  · simp [contacts]
  · intro v used
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    obtain ⟨j,hj,_,rfl⟩ := mem_private.mp ha
    exact live_transport incoming (CNF.mem_distinctVars.mpr (PortedLinearPadding.block_var rootLive (live hi hj)))
  · rw [List.length_map]
    unfold privateNames
    rw [List.length_map]
    decide +kernel
  · intro v used bad
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp bad
    exact not_contact ha (inj eq ▸ hb)
  · exact closed_transport inj out (local_closed positive hi)
  · exact pays_transport inj out (local_pays positive hi)
  · exact List.mem_map_of_mem (mem_private.mpr ⟨k,small,off,rfl⟩)


private theorem proof_on_attachment {n : Nat} (positive : 0 < n) {f g : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (incoming : RowsInto ((image n f).relabel name) g)
    (out : RowsInto g ((image n f).relabel name)) {q : Clause Nat}
    (pad : q ∈ f.distinctVars.flatMap (PortedLinearPadding.block (stride n) (table n))) :
    ∃ l ∈ q.relabel name,l.1 ∈ PrivateWitness.removed 3 24 g := by
  obtain ⟨root,hroot,attached⟩ := List.mem_flatMap.mp pad
  obtain ⟨base,hbase,rfl⟩ := List.mem_map.mp attached
  obtain ⟨i,hi,inCopy⟩ := List.mem_flatMap.mp hbase
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inCopy
  obtain ⟨⟨k,b⟩,hl,off,_⟩ := always_private_literal hq
  have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,b,hl⟩)
  refine ⟨(name (wire n root i k),b),?_,every_private_removed positive (List.mem_range.mp hi) hroot small off
    inj incoming out⟩
  exact List.mem_map_of_mem (f := Prod.map name id)
    (List.mem_map_of_mem (f := Prod.map (address (stride n) root) id)
      (List.mem_map_of_mem (f := Prod.map (place i) id) hl))

theorem recovers_renamed_core {n : Nat} (positive : 0 < n) {f g : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (incoming : RowsInto ((image n f).relabel name) g)
    (out : RowsInto g ((image n f).relabel name)) :
    RowsInto (PrivateWitness.prepare 3 24 g) ((f.relabel (home (stride n))).relabel name) := by
  intro r hr
  obtain ⟨inG,stays⟩ := mem_outside.mp hr
  obtain ⟨s,hs,perm⟩ := out r inG
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  rcases List.mem_append.mp hq with core | pad
  · exact ⟨q.relabel name,List.mem_map_of_mem core,perm⟩
  · obtain ⟨l,hl,marked⟩ := proof_on_attachment positive inj incoming out pad
    exact (stays l (perm.mem_iff.mpr hl) marked).elim

theorem recovers_ordered_core {n : Nat} (positive : 0 < n) (f : CNF Nat) {name : Nat → Nat}
    (inj : Function.Injective name) :
    (PrivateWitness.prepare 3 24 ((image n f).relabel name)).Sublist
      ((f.relabel (home (stride n))).relabel name) := by
  let g := (image n f).relabel name
  let added : CNF Nat := f.distinctVars.flatMap (PortedLinearPadding.block (stride n) (table n))
  let dropped := PrivateWitness.removed 3 24 g
  have self : RowsInto g g := fun r hr => ⟨r,hr,List.Perm.refl r⟩
  have gone : TwoTerminal.outsideRows (added.relabel name) dropped = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨original,still⟩ := mem_outside.mp used
    obtain ⟨q,pad,rfl⟩ := List.mem_map.mp original
    obtain ⟨l,hl,marked⟩ := proof_on_attachment positive inj self self pad
    exact still l hl marked
  have split : g = ((f.relabel (home (stride n))).relabel name) ++ added.relabel name := by
    change List.map (Clause.relabel name) ((f.relabel (home (stride n))) ++ added) = _
    exact List.map_append ..
  change (TwoTerminal.outsideRows g dropped).Sublist ((f.relabel (home (stride n))).relabel name)
  rw [split]
  simp only [TwoTerminal.outsideRows,List.filter_append] at gone ⊢
  rw [gone,List.append_nil]
  exact List.filter_sublist

theorem recovers_all_attached_rows {n : Nat} (positive : 0 < n) (f : CNF Nat) {name : Nat → Nat}
    (inj : Function.Injective name) :
    (PrivateWitness.prepare 3 24 ((image n f).relabel name)).length + 36*n*f.numVars ≤
      ((image n f).relabel name).length := by
  have bound := (recovers_ordered_core positive f inj).length_le
  simp only [CNF.relabel,List.length_map] at bound ⊢
  rw [image_size]
  exact Nat.add_le_add_right bound _

end CanonicalResidual.ThreeAnchorCube
