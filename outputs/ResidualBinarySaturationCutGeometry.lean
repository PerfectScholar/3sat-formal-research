
import ResidualBinarySaturationCutScopes
import ResidualBinarySaturationBufferedRoles

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (Indexed original)
open Encoding (Site core copy link guard key sites site_mem reads)
open Encoding.DetachImage (Presented)
open Padding (Gadget pad freshName)
open RelationalPorts (Lit moved atCopy atOriginal move_mem pull_mem core_mem link_mem origin
  original_ne_copy original_ne_pad copy_ne_pad copy_injective_on)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18000

/-- Every active gadget name belongs to the incidence component of the port. -/
structure Connected (g : Gadget) : Prop where
  active : g.port.1 ∈ g.formula.vars
  reaches : ∀ ns : List Nat, g.port.1 ∈ ns → Closed g.formula ns → g.formula.vars ⊆ ns

abbrev attachName (g : Gadget) (name : Nat → Nat) (s : Site) := name ∘ freshName g (key s)
abbrev privateNames (g : Gadget) (name : Nat → Nat) (s : Site) :=
  g.formula.distinctVars.map (attachName g name s)
abbrev atPort (g : Gadget) (name : Nat → Nat) (s : Site) := attachName g name s g.port.1

theorem image_row {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (shown : Presented g f raw name) {q : Clause Nat} (hq : q ∈ raw) :
    ∃ r ∈ Encoding.encode g f, q.Perm (r.relabel name) := by
  obtain ⟨p,hp,perm⟩ := shown.1 _ hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨r,hr,perm⟩

theorem raw_row {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (shown : Presented g f raw name) {r : Clause Nat} (hr : r ∈ Encoding.encode g f) :
    ∃ q ∈ raw, q.Perm (r.relabel name) := by
  obtain ⟨q,hq,h⟩ := shown.2 _ (List.mem_map_of_mem hr)
  exact ⟨q,hq,h.symm⟩

theorem pad_mem {g : Gadget} {f : CNF Nat} {s : Site} (hs : s ∈ sites f) {q : Clause Nat}
    (hq : q ∈ pad g (key s)) : q ∈ Encoding.encode g f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,hq⟩)

theorem cut_row {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name)
    {r removed q : Clause Nat} (presentation : removed.Perm (r.relabel name)) (hq : q ∈ Encoding.encode g f)
    (different : ∃ l ∈ q, l ∉ r) :
    ∃ out ∈ cut raw removed, out.Perm (q.relabel name) := by
  obtain ⟨out,used,perm⟩ := raw_row shown hq
  obtain ⟨l,hl,off⟩ := different
  exact ⟨out,cut_used used ⟨moved name l,move_mem perm hl,
    fun hit => off (pull_mem inj presentation hit)⟩,perm⟩

theorem pad_diff_skeleton {g : Gadget} {f : CNF Nat} {s : Site} {p r : Clause Nat}
    (hp : p ∈ pad g (key s)) (hr : r ∈ Encoding.skeleton g f) :
    ∃ l ∈ p, l ∉ r := by
  by_contra! sub
  have all : support p ⊆ support r := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    exact support_mem.mpr ⟨l,sub l hl,rfl⟩
  have fixed : ∀ v ∈ support p, v = (guard g s).1 :=
    fun v hv => Encoding.skeleton_pad hr hp (Finset.mem_inter.mpr ⟨all hv,hv⟩)
  have many := ((Padding.pad_shape g (key s)).1.1 p hp).2
  have small := Padding.singleton_cap (guard g s).1 fixed
  omega

theorem key_inj {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (eq : key s = key t) : s = t :=
  copy_injective_on hs ht (congrArg (fun k => 4*k+1) eq)

theorem pad_to_pad_diff {g : Gadget} {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (off : s ≠ t) {p r : Clause Nat} (hp : p ∈ pad g (key s)) (hr : r ∈ pad g (key t)) :
    ∃ l ∈ p, l ∉ r := by
  have live : p ≠ [] := by
    intro eq
    have len := ((Padding.pad_shape g (key s)).1.1 p hp).1
    simp [eq] at len
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil p live
  refine ⟨l,hl,fun bad => ?_⟩
  obtain ⟨x,hx,first⟩ := Padding.pad_names hp (support_mem.mpr ⟨l,hl,rfl⟩)
  obtain ⟨y,hy,second⟩ := Padding.pad_names hr (support_mem.mpr ⟨l,bad,rfl⟩)
  exact off (key_inj hs ht (Padding.freshName_eq hx hy (first.symm.trans second)).1)

theorem copy_not_pad {g : Gadget} {s t : Site} {r : Clause Nat} (hr : r ∈ pad g (key t)) (b : Bool) :
    (copy s,b) ∉ r := by
  intro h
  obtain ⟨w,_,eq⟩ := Padding.pad_names hr (support_mem.mpr ⟨(copy s,b),h,rfl⟩)
  exact copy_ne_pad g s _ w eq

theorem positive_copy_not_link {g : Gadget} {s t : Site} : (copy s,true) ∉ link g t := by
  intro h
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with x | x | x
  · exact (by decide : true ≠ false) (congrArg Prod.snd x)
  · exact original_ne_copy _ _ (congrArg Prod.fst x).symm
  · exact copy_ne_pad g _ _ _ (congrArg Prod.fst x)

theorem core_in_cut {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {p : Indexed}
    (inj : Function.Injective name) (shown : Presented g f raw name) (hp : p ∈ f.zipIdx)
    {r removed : Clause Nat} (presentation : removed.Perm (r.relabel name))
    (outside : (copy (p,0),true) ∉ r) :
    ∃ q ∈ cut raw removed, q.Perm ((core p).relabel name) :=
  cut_row inj shown presentation (core_mem hp)
    ⟨(copy (p,0),true),List.mem_cons_self ..,outside⟩

theorem link_of_other {g : Gadget} {f : CNF Nat} {s t : Site}
    (hs : s ∈ sites f) (ht : t ∈ sites f) (off : s ≠ t) : (copy s,false) ∉ link g t := by
  intro hit
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h | h | h
  · exact off (copy_injective_on hs ht (congrArg Prod.fst h))
  · exact original_ne_copy _ _ (congrArg Prod.fst h).symm
  · exact copy_ne_pad g _ _ _ (congrArg Prod.fst h)

theorem link_not_core {s : Site} {p : Indexed} : (copy s,false) ∉ core p := by simp [core]

theorem extend_scope {h : CNF Nat} {ns : List Nat} {name : Nat → Nat}
    (closed : Closed h ns) {q r : Clause Nat} (hq : q ∈ h) (view : q.Perm (r.relabel name))
    {a b : Lit} (aUsed : a ∈ r) (bUsed : b ∈ r) (touch : name a.1 ∈ ns) :
    name b.1 ∈ ns :=
  closed q hq (moved name a) (move_mem view aUsed) touch (moved name b) (move_mem view bUsed)

theorem pad_scope_subset {g : Gadget} {name : Nat → Nat} {s : Site} {h : CNF Nat}
    {ns : List Nat} (conn : Connected g) (closed : Closed h ns) (start : atPort g name s ∈ ns)
    (rows : ∀ q ∈ pad g (key s), ∃ r ∈ h, r.Perm (q.relabel name)) :
    privateNames g name s ⊆ ns := by
  let pull := g.formula.distinctVars.filter (fun x => ns.contains (attachName g name s x))
  have start' : g.port.1 ∈ pull :=
    List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr conn.active,List.contains_iff_mem.mpr start⟩
  have closed' : Closed g.formula pull := by
    intro q hq l hl on t ht
    obtain ⟨r,hr,view⟩ := rows _ (List.mem_map_of_mem hq)
    have seen := extend_scope closed hr view
      (List.mem_map_of_mem (f := fun l : Lit => (freshName g (key s) l.1,l.2)) hl)
      (List.mem_map_of_mem (f := fun l : Lit => (freshName g (key s) l.1,l.2)) ht)
      (List.contains_iff_mem.mp (List.mem_filter.mp on).2)
    exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨q,hq,t.2,by cases t; exact ht⟩),List.contains_iff_mem.mpr seen⟩
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  exact List.contains_iff_mem.mp (List.mem_filter.mp (conn.reaches pull start' closed'
    (CNF.mem_distinctVars.mp ht))).2

theorem copy_and_pad_too_large {g : Gadget} {name : Nat → Nat} {s : Site} {h : CNF Nat}
    {ns : List Nat} (inj : Function.Injective name) (conn : Connected g) (closed : Closed h ns)
    (touch : atCopy name s ∈ ns) (limit : ns.length ≤ g.formula.numVars)
    (wire : ∃ q ∈ h, q.Perm ((link g s).relabel name))
    (rows : ∀ q ∈ pad g (key s), ∃ r ∈ h, r.Perm (q.relabel name)) : False := by
  obtain ⟨q,hq,view⟩ := wire
  have port : atPort g name s ∈ ns :=
    extend_scope closed hq view (a := (copy s,false)) (b := guard g s)
      (by simp [link]) (by simp [link]) touch
  have covered := pad_scope_subset conn closed port rows
  have noCopy : atCopy name s ∉ privateNames g name s := by
    intro used
    obtain ⟨t,_,eq⟩ := List.mem_map.mp used
    exact copy_ne_pad g _ _ _ (inj eq.symm)
  have unique : (atCopy name s :: privateNames g name s).Nodup :=
    List.nodup_cons.mpr ⟨noCopy,(CNF.nodup_distinctVars g.formula).map
      (inj.comp (Padding.freshName_injective g (key s)))⟩
  have spans : (atCopy name s :: privateNames g name s).toFinset ⊆ ns.toFinset := by
    intro w hw
    rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with rfl | used
    · exact List.mem_toFinset.mpr touch
    · exact List.mem_toFinset.mpr (covered used)
  have count := (Finset.card_le_card spans).trans (List.toFinset_card_le ns)
  rw [List.toFinset_card_of_nodup unique,List.length_cons,List.length_map,CNF.length_distinctVars] at count
  omega

theorem core_spreads {name : Nat → Nat} {p : Indexed} {h : CNF Nat} {ns : List Nat}
    (closed : Closed h ns) (coreRow : ∃ q ∈ h, q.Perm ((core p).relabel name))
    {i j : Nat} (hi : i < 3) (hj : j < 3) (seen : atCopy name (p,i) ∈ ns) :
    atCopy name (p,j) ∈ ns := by
  obtain ⟨q,hq,view⟩ := coreRow
  have atCore (k : Nat) (hk : k < 3) : (copy (p,k),true) ∈ core p := by
    interval_cases k <;> simp [core]
  exact extend_scope closed hq view (atCore i hi) (atCore j hj) seen

private theorem alternative_site {f : CNF Nat} {p : Indexed} (hp : p ∈ f.zipIdx) (t : Site) :
    ∃ j < 3, (p,j) ∈ sites f ∧ (p,j) ≠ t := by
  by_cases t0 : (p,0) = t
  · refine ⟨1,by decide,(site_mem (s := (p,1))).mpr ⟨hp,by change 1 < 3; decide⟩,fun h => ?_⟩
    exact (by decide : (1 : Nat) ≠ 0) (congrArg Prod.snd (h.trans t0.symm))
  · exact ⟨0,by decide,(site_mem (s := (p,0))).mpr ⟨hp,by change 0 < 3; decide⟩,t0⟩

theorem copy_outside_small_scope {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (conn : Connected g) (shown : Presented g f raw name)
    {removed : Clause Nat} (taken : removed ∈ raw) {ns : List Nat}
    (closed : Closed (cut raw removed) ns) (limit : ns.length ≤ g.formula.numVars)
    {s : Site} (hs : s ∈ sites f) : atCopy name s ∉ ns := by
  intro touched
  obtain ⟨r,hr,presentation⟩ := image_row shown taken
  have large {t : Site} (ht : t ∈ sites f) (hit : atCopy name t ∈ ns)
      (wire : (copy t,false) ∉ r)
      (pads : ∀ q ∈ pad g (key t), ∃ l ∈ q, l ∉ r) : False :=
    copy_and_pad_too_large inj conn closed hit limit
      (cut_row inj shown presentation (link_mem ht) ⟨(copy t,false),by simp [link],wire⟩)
      (fun q hq => cut_row inj shown presentation (pad_mem ht hq) (pads q hq))
  obtain ⟨p,i⟩ := s
  obtain ⟨hp,hi⟩ := site_mem.mp hs
  cases origin hr with
  | @hub q hq =>
    exact large hs touched link_not_core
      (fun _ h => pad_diff_skeleton h (List.mem_append_left _ (List.mem_map_of_mem hq)))
  | @wire t ht =>
    obtain ⟨j,hj,atSite,away⟩ := alternative_site hp t
    have coreView := core_in_cut inj shown hp presentation positive_copy_not_link
    exact large atSite (core_spreads closed coreView hi hj touched) (link_of_other atSite ht away)
      (fun _ h => pad_diff_skeleton h (List.mem_append_right _ (List.mem_map_of_mem ht)))
  | @pocket t q ht hq =>
    obtain ⟨j,hj,atSite,away⟩ := alternative_site hp t
    have coreView := core_in_cut inj shown hp presentation (copy_not_pad hq true)
    exact large atSite (core_spreads closed coreView hi hj touched) (copy_not_pad hq false)
      (fun _ h => pad_to_pad_diff atSite ht away h hq)

theorem original_outside_small_scope {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (conn : Connected g) (shown : Presented g f raw name)
    {removed : Clause Nat} (taken : removed ∈ raw) {ns : List Nat}
    (closed : Closed (cut raw removed) ns) (limit : ns.length ≤ g.formula.numVars)
    (active : ns ⊆ (cut raw removed).distinctVars) (v : Nat) : atOriginal name v ∉ ns := by
  intro touched
  obtain ⟨q,hq,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (active touched))
  obtain ⟨r,hr,perm⟩ := image_row shown (List.mem_filter.mp hq).1
  have used : (original v,b) ∈ r := pull_mem inj perm hl
  cases origin hr with
  | @hub p hp =>
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with e | e | e <;> exact original_ne_copy _ _ (congrArg Prod.fst e)
  | @wire s hs =>
    exact copy_outside_small_scope inj conn shown taken closed limit hs
      (extend_scope closed hq perm used (b := (copy s,false)) (by simp [link]) touched)
  | @pocket s p hs inside =>
    obtain ⟨t,_,eq⟩ := Padding.pad_names inside (support_mem.mpr ⟨(original v,b),used,rfl⟩)
    exact original_ne_pad g _ _ t eq

#print axioms copy_outside_small_scope
#print axioms original_outside_small_scope

end CanonicalResidual.LocalBinary.CutScopes
