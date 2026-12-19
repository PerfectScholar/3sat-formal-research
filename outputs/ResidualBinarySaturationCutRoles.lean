
import ResidualBinarySaturationCutGeometry
import ResidualBinarySaturationBufferedProjection

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open Encoding (Site core copy link guard key sites site_mem reads)
open Encoding.DetachImage (Presented)
open Padding (Gadget pad freshName)
open RelationalPorts (Lit moved atCopy atOriginal move_mem pull_mem link_mem origin
  original_ne_copy original_ne_pad copy_ne_pad copy_injective_on Roles)

set_option maxHeartbeats 1900000

theorem copy_negative_owner {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name)
    {s : Site} (hs : s ∈ sites f) {q : Clause Nat} (hq : q ∈ raw) (used : (atCopy name s,false) ∈ q) :
    q.Perm ((link g s).relabel name) := by
  obtain ⟨r,hr,perm⟩ := image_row shown hq
  have hit : (copy s,false) ∈ r := pull_mem inj perm used
  cases origin hr with
  | hub => exact (link_not_core hit).elim
  | @wire t ht =>
    by_cases same : s = t
    · rwa [same]
    · exact (link_of_other hs ht same hit).elim
  | @pocket t p ht hp => exact (copy_not_pad hp false hit).elim

private theorem pad_names_active {g : Gadget} {s : Site} {q : Clause Nat} (hq : q ∈ pad g (key s))
    {l : Lit} (hl : l ∈ q) {name : Nat → Nat} :
    name l.1 ∈ privateNames g name s := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  exact List.mem_map_of_mem (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,hr,t.2,by cases t; exact ht⟩))

private theorem link_distinct_ports {g : Gadget} {s : Site} {name : Nat → Nat}
    (inj : Function.Injective name) {q : Clause Nat}
    (presentation : q.Perm ((link g s).relabel name)) (v : Nat) (inG : v ∈ privateNames g name s)
    (inRow : ∃ b, (v,b) ∈ q) : v = atPort g name s := by
  obtain ⟨b,used⟩ := inRow
  obtain ⟨t,_,eq⟩ := List.mem_map.mp inG
  have used' : (attachName g name s t,b) ∈ q := eq.symm ▸ used
  have source : (freshName g (key s) t,b) ∈ link g s := pull_mem inj presentation used'
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with h | h | h
  · exact (copy_ne_pad g _ _ _ (congrArg Prod.fst h).symm).elim
  · exact (original_ne_pad g _ _ _ (congrArg Prod.fst h).symm).elim
  · exact eq.symm.trans (congrArg (fun l : Lit => name l.1) h)

private theorem wire_avoid {g : Gadget} {s : Site} {name : Nat → Nat}
    (inj : Function.Injective name) {q : Clause Nat}
    (presentation : q.Perm ((link g s).relabel name)) :
    avoid q (atPort g name s) ∉ privateNames g name s := by
  let v := atPort g name s
  let p := fun l : Lit => l.1 != v
  have hit : (atCopy name s,false) ∈ q := move_mem presentation (l := (copy s,false)) (by simp [link])
  have off : p (atCopy name s,false) = true := by
    exact bne_iff_ne.mpr (fun h => copy_ne_pad g _ _ _ (inj h))
  cases result : q.find? p with
  | none => exact ((List.find?_eq_none.mp result) _ hit off).elim
  | some l =>
    have test : p l = true := List.find?_some result
    have different : l.1 ≠ v := bne_iff_ne.mp test
    have selected : avoid q v = l.1 := by
      change ((q.find? p).getD (v,false)).1 = l.1
      rw [result]
      rfl
    intro inside
    exact different (link_distinct_ports inj presentation l.1 (selected ▸ inside)
      ⟨l.2,by cases l; exact List.mem_of_find?_eq_some result⟩)

private theorem pad_closed_behind_wire {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name)
    {s : Site} (hs : s ∈ sites f) {wire : Clause Nat}
    (presentation : wire.Perm ((link g s).relabel name)) :
    Closed (cut raw wire) (privateNames g name s) := by
  intro row hrow l hl touched t ht
  obtain ⟨r,hr,same⟩ := image_row shown (List.mem_filter.mp hrow).1
  obtain ⟨v,hv,hname⟩ := List.mem_map.mp touched
  have used : (freshName g (key s) v,l.2) ∈ r :=
    pull_mem inj same (show moved name (freshName g (key s) v,l.2) ∈ row by
      change (l.1,l.2) ∈ row at hl
      change name (freshName g (key s) v) = l.1 at hname
      simpa only [moved,hname] using hl)
  cases origin hr with
  | hub =>
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with e | e | e <;> exact (copy_ne_pad g _ _ _ (congrArg Prod.fst e).symm).elim
  | @wire u hu =>
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with e | e | e
    · exact (copy_ne_pad g _ _ _ (congrArg Prod.fst e).symm).elim
    · exact (original_ne_pad g _ _ _ (congrArg Prod.fst e).symm).elim
    · have ids := (Padding.freshName_eq (g.range v (CNF.mem_distinctVars.mp hv))
        g.portBound (congrArg Prod.fst e)).1
      obtain rfl := key_inj hs hu ids
      have eq := same.trans presentation.symm
      have same' : ChainMatching.Layout.sameLits row wire = true :=
        (ChainMatching.Layout.sameLits_exact ..).mpr ⟨fun _ => eq.mem_iff.mp,fun _ => eq.mem_iff.mpr⟩
      rw [cut_avoids hrow] at same'
      contradiction
  | @pocket u p hu hp =>
    obtain ⟨w,range,eq⟩ := Padding.pad_names hp
      (support_mem.mpr ⟨(freshName g (key s) v,l.2),used,rfl⟩)
    have ids := (Padding.freshName_eq (g.range v (CNF.mem_distinctVars.mp hv)) range eq).1
    obtain rfl := key_inj hs hu ids
    obtain ⟨b,hb,ident⟩ := List.mem_map.mp (same.mem_iff.mp ht)
    exact (congrArg Prod.fst ident) ▸ pad_names_active hp hb

theorem discovers_pad {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (conn : Connected g) (shown : Presented g f raw name)
    {s : Site} (hs : s ∈ sites f) :
    privateNames g name s ⊆ marks g.formula.numVars raw := by
  obtain ⟨wire,inRaw,presentation⟩ := raw_row shown (link_mem hs)
  let v := atPort g name s
  let ns := privateNames g name s
  let k := g.formula.numVars
  have pads : ∀ q ∈ pad g (key s), ∃ r ∈ cut raw wire, r.Perm (q.relabel name) :=
    fun q hq => cut_row inj shown presentation (pad_mem hs hq)
      (pad_diff_skeleton hq (List.mem_append_right _ (List.mem_map_of_mem hs)))
  have portMem : v ∈ ns := List.mem_map_of_mem (CNF.mem_distinctVars.mpr conn.active)
  have active : v ∈ (cut raw wire).distinctVars := by
    obtain ⟨p,hp,b,hb⟩ := CNF.mem_vars.mp conn.active
    obtain ⟨q,hq,view⟩ := pads _ (List.mem_map_of_mem hp)
    have used := move_mem view (l := (freshName g (key s) g.port.1,b))
      (List.mem_map_of_mem (f := fun l : Lit => (freshName g (key s) l.1,l.2)) hb)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,used⟩)
  have len : ns.length ≤ k := by rw [List.length_map,CNF.length_distinctVars]
  have closed := pad_closed_behind_wire inj shown hs presentation
  have reaches (ys : List Nat) (start : v ∈ ys)
      (isClosed : ∀ q ∈ cut raw wire, ∀ l ∈ q, l.1 ∈ ys →
        ∀ t ∈ q, t.1 ∈ ns → t.1 ∈ ys) : ns ⊆ ys := by
    let pull := g.formula.distinctVars.filter (fun x => ys.contains (attachName g name s x))
    have start' : g.port.1 ∈ pull :=
      List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr conn.active,List.contains_iff_mem.mpr start⟩
    have closed' : Closed g.formula pull := by
      intro q hq l hl incl t ht
      obtain ⟨r,hr,view⟩ := pads _ (List.mem_map_of_mem hq)
      let lift (l : Lit) := (freshName g (key s) l.1,l.2)
      have gotL := move_mem view (l := lift l) (List.mem_map_of_mem (f := lift) hl)
      have gotT := move_mem view (l := lift t) (List.mem_map_of_mem (f := lift) ht)
      have tActive : t.1 ∈ g.formula.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
        ⟨q,hq,t.2,by cases t; exact ht⟩)
      exact List.mem_filter.mpr ⟨tActive,List.contains_iff_mem.mpr
        (isClosed r hr _ gotL (List.contains_iff_mem.mp (List.mem_filter.mp incl).2)
          _ gotT (List.mem_map_of_mem tActive))⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp (conn.reaches pull start' closed'
      (CNF.mem_distinctVars.mp ht))).2
  have checked := checked_of_scope portMem active len (wire_avoid inj presentation) closed reaches
  intro x hx
  have seen : (v,g.port.2) ∈ wire := move_mem presentation (l := guard g s) (by simp [link])
  exact marked_iff.mpr ⟨wire,inRaw,(v,g.port.2),seen,checked.1,checked.2 hx⟩

theorem discover_roles {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (conn : Connected g) (shown : Presented g f raw name) :
    Roles g f raw name (marks g.formula.numVars raw) := by
  refine ⟨?_,?_,?_,?_,copy_negative_owner inj shown⟩
  · intro v hit
    obtain ⟨r,hr,l,hl,ok,near⟩ := marked_iff.mp hit
    obtain ⟨active,_,cap,closed⟩ := checked_info ok
    exact original_outside_small_scope inj conn shown hr closed cap active v near
  · intro s hs hit
    obtain ⟨r,hr,l,hl,ok,near⟩ := marked_iff.mp hit
    obtain ⟨_,_,cap,closed⟩ := checked_info ok
    exact copy_outside_small_scope inj conn shown hr closed cap hs near
  · intro s hs
    exact discovers_pad inj conn shown hs (List.mem_map_of_mem (CNF.mem_distinctVars.mpr conn.active))
  · intro s hs r q hp perm
    have nonempty : r ≠ [] := by
      intro empty
      have len := ((Padding.pad_shape g (key s)).1.1 r hp).1
      simp [empty] at len
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
    exact ⟨moved name l,move_mem perm hl, discovers_pad inj conn shown hs (pad_names_active hp hl)⟩

#print axioms discover_roles

end CanonicalResidual.LocalBinary.CutScopes
