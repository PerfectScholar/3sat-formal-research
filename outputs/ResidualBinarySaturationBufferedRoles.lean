import ResidualScopeGuardStarTriangleFreeBuffered
import ResidualScopeGuardStarTriangleFreeDetach
import ResidualBinarySaturationRelationalPorts

namespace CanonicalResidual.LocalBinary.RelationalPorts

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Encoding (Site core copy guard key link sites site_mem reads)
open Padding (Gadget buffered centers leaf marker markers pad freshName)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (Indexed original same_index)
open Encoding.DetachImage (Presented)

set_option maxHeartbeats 1650000
set_option maxRecDepth 16500

abbrev moved (name : Nat → Nat) (l : Lit) : Lit := (name l.1,l.2)
abbrev atCopy (name : Nat → Nat) (s : Site) := name (copy s)
abbrev atOriginal (name : Nat → Nat) (v : Nat) := name (original v)
abbrev atPad (g : Gadget) (name : Nat → Nat) (s : Site) (v : Nat) :=
  name (freshName (buffered g) (key s) v)

theorem move_mem {name : Nat → Nat} {r q : Clause Nat} (perm : q.Perm (r.relabel name))
    {l : Lit} (hl : l ∈ r) : moved name l ∈ q := perm.mem_iff.mpr (List.mem_map_of_mem hl)

theorem pull_mem {name : Nat → Nat} (inj : Function.Injective name) {r q : Clause Nat}
    (perm : q.Perm (r.relabel name)) {l : Lit} (hl : moved name l ∈ q) : l ∈ r := by
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  have signs : k.2 = l.2 := @congrArg Lit Bool (Prod.map name id k) (moved name l) Prod.snd eq
  have kept : k = l := Prod.ext (inj (congrArg Prod.fst eq)) signs
  exact kept ▸ hk

theorem take_raw {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (shown : Presented (buffered g) f raw name) {r : Clause Nat} (hr : r ∈ Encoding.encode (buffered g) f) :
    ∃ q ∈ raw, q.Perm (r.relabel name) := by
  obtain ⟨q,hq,h⟩ := shown.2 _ (List.mem_map_of_mem hr)
  exact ⟨q,hq,h.symm⟩

theorem take_image {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (shown : Presented (buffered g) f raw name) {q : Clause Nat} (hq : q ∈ raw) :
    ∃ r ∈ Encoding.encode (buffered g) f, q.Perm (r.relabel name) := by
  obtain ⟨p,inImage,perm⟩ := shown.1 _ hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inImage
  exact ⟨r,hr,perm⟩

theorem core_mem {g : Gadget} {f : CNF Nat} {p : Indexed} (hp : p ∈ f.zipIdx) :
    core p ∈ Encoding.encode g f :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))

theorem link_mem {g : Gadget} {f : CNF Nat} {s : Site} (hs : s ∈ sites f) :
    link g s ∈ Encoding.encode g f :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs))

private theorem pad_mem {g : Gadget} {f : CNF Nat} {s : Site} (hs : s ∈ sites f) {r : Clause Nat}
    (hr : r ∈ pad g (key s)) : r ∈ Encoding.encode g f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,hr⟩)

inductive Origin (g : Gadget) (f : CNF Nat) : Clause Nat → Prop
  | hub {p : Indexed} : p ∈ f.zipIdx → Origin g f (core p)
  | wire {s : Site} : s ∈ sites f → Origin g f (link g s)
  | pocket {s : Site} {r : Clause Nat} : s ∈ sites f → r ∈ pad g (key s) → Origin g f r

theorem origin {g : Gadget} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ Encoding.encode g f) :
    Origin g f r := by
  rcases List.mem_append.mp hr with main | attached
  · rcases List.mem_append.mp main with cores | links
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp cores
      exact .hub hp
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp links
      exact .wire hs
  · obtain ⟨s,hs,padRow⟩ := List.mem_flatMap.mp attached
    exact .pocket hs padRow

theorem original_ne_copy (v : Nat) (s : Site) : original v ≠ copy s := by
  unfold original copy
  omega

theorem original_ne_pad (g : Gadget) (v k t : Nat) : original v ≠ freshName g k t := by
  unfold original freshName
  omega

theorem copy_ne_pad (g : Gadget) (s : Site) (k t : Nat) : copy s ≠ freshName g k t := by
  unfold copy freshName
  omega

theorem copy_injective_on {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (eq : copy s = copy t) : s = t := by
  obtain ⟨hr,hj⟩ := site_mem.mp hs
  obtain ⟨hp,hk⟩ := site_mem.mp ht
  unfold copy key at eq
  exact Prod.ext (same_index hr hp (by omega)) (by omega)

private theorem leaf_no_neg_image {g : Gadget} {f : CNF Nat} {s : Site} {v i : Nat}
    (center : v ∈ centers g) (side : i < 2) {r : Clause Nat} (hr : r ∈ Encoding.encode (buffered g) f) :
    (freshName (buffered g) (key s) (leaf g v i),false) ∉ r := by
  intro bad
  have range := Padding.leaf_range center side
  cases origin hr with
  | hub =>
    simp [core] at bad
  | @wire t _ =>
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with same | same | same
    · exact (copy_ne_pad (buffered g) t _ _) (congrArg Prod.fst same).symm
    · exact (original_ne_pad (buffered g) (reads t).1 _ _) (congrArg Prod.fst same).symm
    · have eq : freshName (buffered g) (key s) (leaf g v i) =
          freshName (buffered g) (key t) (buffered g).port.1 := congrArg Prod.fst same
      have endEq := (Padding.freshName_eq range (buffered g).portBound eq).2
      change g.bound+2*v+i = g.port.1 at endEq
      have small := g.portBound
      omega
  | @pocket t _ _ inside =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inside
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp bad
    have bit : l.2 = false := congrArg Prod.snd eq
    have idEq : freshName (buffered g) (key t) l.1 =
        freshName (buffered g) (key s) (leaf g v i) := congrArg Prod.fst eq
    change q ∈ g.formula ++ markers g at hq
    rcases List.mem_append.mp hq with old | decoration
    · have oldRange := g.range l.1 (CNF.mem_vars.mpr ⟨q,old,l.2,by simpa using hl⟩)
      have ltBuffered : l.1 < (buffered g).bound := by
        change l.1 < 3*g.bound
        omega
      have small := (Padding.freshName_eq ltBuffered range idEq).2
      unfold leaf at small
      omega
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp decoration
      simp only [marker,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> contradiction

theorem buffered_mark {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented (buffered g) f raw name)
    {s : Site} (hs : s ∈ sites f) {v : Nat} (center : v ∈ centers g) : atPad g name s v ∈ marks raw := by
  let p := (marker g v).relabel (freshName (buffered g) (key s))
  have attached : p ∈ pad (buffered g) (key s) :=
    List.mem_map_of_mem (List.mem_append_right _ (Padding.marker_mem center))
  obtain ⟨q,hq,same⟩ := take_raw shown (pad_mem hs attached)
  apply marked_exact.mpr
  refine ⟨q,hq,move_mem same (l := (freshName (buffered g) (key s) v,true)) (by simp [p,marker,Clause.relabel,Prod.map]),?_,?_⟩
  · intro l hl
    have shown := same.mem_iff.mp hl
    simp only [p,marker,Clause.relabel,List.map_cons,List.map_nil,Prod.map,id,List.mem_cons,List.not_mem_nil,or_false] at shown
    rcases shown with rfl | rfl | rfl <;> rfl
  · intro l hl away
    have offered := same.mem_iff.mp hl
    simp only [p,marker,Clause.relabel,List.map_cons,List.map_nil,Prod.map,id,List.mem_cons,List.not_mem_nil,or_false] at offered
    rcases offered with rfl | rfl | rfl
    · exact (away rfl).elim
    · apply (freePositive_exact ..).mpr
      intro r hr used
      obtain ⟨s₀,h₀,perm⟩ := take_image shown hr
      exact leaf_no_neg_image center (i := 0) (by decide) h₀ (pull_mem inj perm used)
    · apply (freePositive_exact ..).mpr
      intro r hr used
      obtain ⟨s₀,h₀,perm⟩ := take_image shown hr
      exact leaf_no_neg_image center (i := 1) (by decide) h₀ (pull_mem inj perm used)

theorem no_original_mark {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented (buffered g) f raw name) (v : Nat) :
    atOriginal name v ∉ marks raw := by
  intro used
  obtain ⟨q,hq,touched,positive,_⟩ := marked_exact.mp used
  obtain ⟨r,hr,perm⟩ := take_image shown hq
  have hit : (original v,true) ∈ r := pull_mem inj perm touched
  cases origin hr with
  | @hub p hp =>
    simp only [core,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true] at hit
    rcases hit with a | b | c <;> exact (original_ne_copy _ _ (by assumption))
  | @wire s _ =>
    exact (by decide : false ≠ true) (positive _ (move_mem perm (l := (copy s,false)) (by simp [link])))
  | @pocket s _ atSite used =>
    obtain ⟨w,_,eq⟩ := Padding.pad_names used (support_mem.mpr ⟨(original v,true),hit,rfl⟩)
    exact original_ne_pad (buffered g) _ _ _ eq

theorem copy_negative_owner {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented (buffered g) f raw name)
    {s : Site} (hs : s ∈ sites f) {q : Clause Nat} (hq : q ∈ raw) (used : (atCopy name s,false) ∈ q) :
    q.Perm ((link (buffered g) s).relabel name) := by
  obtain ⟨r,hr,perm⟩ := take_image shown hq
  have hit : (copy s,false) ∈ r := pull_mem inj perm used
  cases origin hr with
  | hub => simp [core] at hit
  | @wire t ht =>
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with eq | eq | eq
    · have matchSite := copy_injective_on hs ht (congrArg Prod.fst eq)
      exact matchSite ▸ perm
    · exact (original_ne_copy _ _ (congrArg Prod.fst eq).symm).elim
    · exact (copy_ne_pad (buffered g) _ _ _ (congrArg Prod.fst eq)).elim
  | @pocket t _ _ hq =>
    obtain ⟨u,_,eq⟩ := Padding.pad_names hq (support_mem.mpr ⟨(copy s,false),hit,rfl⟩)
    exact (copy_ne_pad (buffered g) _ _ _ eq).elim

theorem no_copy_mark {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented (buffered g) f raw name) (s : Site) :
    atCopy name s ∉ marks raw := by
  intro used
  obtain ⟨q,hq,touched,positive,free⟩ := marked_exact.mp used
  obtain ⟨r,hr,perm⟩ := take_image shown hq
  have hit : (copy s,true) ∈ r := pull_mem inj perm touched
  cases origin hr with
  | @hub p hp =>
    have pair {j : Nat} (hj : j < 3) (h : (copy (p,j),true) ∈ core p) :
        atCopy name (p,j) = atCopy name s := by
      obtain ⟨t,ht,related⟩ := take_raw shown (link_mem (g := buffered g) ((site_mem (s := (p,j))).mpr ⟨hp,hj⟩))
      have negative : (atCopy name (p,j),false) ∈ t := move_mem related (l := (copy (p,j),false)) (by simp [link])
      by_contra ne
      have safe := free (moved name (copy (p,j),true)) (move_mem perm h) ne
      exact (freePositive_exact ..).mp safe t ht negative
    have left := pair (j := 0) (by decide) (by simp [core])
    have right := pair (j := 1) (by decide) (by simp [core])
    have nums := inj (left.trans right.symm)
    change 4*(3*p.2+0)+1 = 4*(3*p.2+1)+1 at nums
    omega
  | @wire t _ =>
    exact (by decide : false ≠ true) (positive _ (move_mem perm (l := (copy t,false)) (by simp [link])))
  | @pocket t _ _ used =>
    obtain ⟨w,_,eq⟩ := Padding.pad_names used (support_mem.mpr ⟨(copy s,true),hit,rfl⟩)
    exact (copy_ne_pad (buffered g) _ _ _ eq).elim

theorem pad_has_mark {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented (buffered g) f raw name)
    {s : Site} (hs : s ∈ sites f) {r q : Clause Nat}
    (inside : r ∈ pad (buffered g) (key s)) (perm : q.Perm (r.relabel name)) :
    ∃ l ∈ q, l.1 ∈ marks raw := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inside
  change p ∈ g.formula ++ markers g at hp
  rcases List.mem_append.mp hp with old | added
  · have nonempty : p ≠ [] := by
      intro h
      have size := (g.shape.1.1 p old).1
      simp [h] at size
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil p nonempty
    have v : l.1 ∈ g.formula.vars := CNF.mem_vars.mpr ⟨p,old,l.2,by simpa using hl⟩
    exact ⟨(atPad g name s l.1,l.2),move_mem perm (List.mem_map_of_mem hl),
      buffered_mark inj shown hs (Padding.active_center g v)⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp added
    exact ⟨(atPad g name s v,true),move_mem perm (List.mem_map_of_mem (a := (v,true)) (by simp [marker])),
      buffered_mark inj shown hs hv⟩

#print axioms buffered_mark
#print axioms no_original_mark
#print axioms copy_negative_owner
#print axioms no_copy_mark
#print axioms pad_has_mark

end CanonicalResidual.LocalBinary.RelationalPorts
