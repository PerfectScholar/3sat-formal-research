import ResidualScopeGuardStarTriangleFreeNative
import ResidualSemanticSupportParityCatalogPermutation
import ResidualSemanticSupportForcedFloodDetach

/-! Every private #465 padding attachment is removed without observing its labels. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open Padding (Gadget freshName pad)
open SemanticSupport.ParityCatalog (RowsInto clause_eval_perm)
open SemanticSupport.NeutralFlood (Fits pinned)
open SemanticSupport.ForcedFlood (learns_unit_of_pocket)
open SemanticSupport.ForcedFlood.Detach (learned squeeze)
open TwoTerminal (Names localRows mem_local)

set_option maxHeartbeats 1500000
local notation "trimPockets" => SemanticSupport.ForcedFlood.Detach.normalize

def Presented (g : Gadget) (f raw : CNF Nat) (name : Nat → Nat) : Prop :=
  RowsInto raw ((encode g f).relabel name) ∧ RowsInto ((encode g f).relabel name) raw

def localName (g : Gadget) (name : Nat → Nat) (s : Site) : Nat → Nat :=
  name ∘ freshName g (key s)

def port (g : Gadget) (name : Nat → Nat) (s : Site) : Nat :=
  localName g name s g.port.1

def interior (g : Gadget) (name : Nat → Nat) (s : Site) : Names :=
  (g.formula.distinctVars.filter (· != g.port.1)).map (localName g name s)

private theorem name_inj {name : Nat → Nat} (inj : Function.Injective name) (g : Gadget) (s : Site) :
    Function.Injective (localName g name s) :=
  inj.comp (Padding.freshName_injective g (key s))

private theorem interior_iff {g : Gadget} {name : Nat → Nat} {s : Site} {v : Nat} :
    v ∈ interior g name s ↔ ∃ t ∈ g.formula.distinctVars, t ≠ g.port.1 ∧ localName g name s t = v := by
  simp [interior,and_assoc]

private theorem off_port {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name) (s : Site) :
    port g name s ∉ interior g name s := by
  intro hit
  obtain ⟨t,_,ne,eq⟩ := interior_iff.mp hit
  exact ne (name_inj inj g s eq)

private theorem pad_name_origin {g : Gadget} {s : Site} {r : Clause Nat} (hr : r ∈ pad g (key s))
    {v : Nat} (hit : v ∈ support r) : ∃ t ∈ g.formula.distinctVars, v = freshName g (key s) t := by
  obtain ⟨r,listed,rfl⟩ := List.mem_map.mp hr
  rw [LinearEncoding.support_relabel] at hit
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨⟨u,b⟩,used,same⟩ := support_mem.mp ht
  change u = t at same
  subst u
  exact ⟨t,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,b,used⟩),rfl⟩

private theorem atom_of_pad {g : Gadget} {s : Site} {r : Clause Nat} (hr : r ∈ pad g (key s)) :
    ∃ l ∈ r, l.1 ≠ (guard g s).1 := by
  by_contra! missing
  have small : (support r).card ≤ 1 := Padding.singleton_cap (guard g s).1 (by
    intro v hv
    obtain ⟨l,hl,eq⟩ := support_mem.mp hv
    exact eq.symm.trans (missing l hl))
  have large := ((Padding.pad_shape g (key s)).1.1 r hr).2
  omega

private theorem member_pad {g : Gadget} {f : CNF Nat} {s : Site} (hs : s ∈ sites f)
    {r : Clause Nat} (hr : r ∈ pad g (key s)) : r ∈ encode g f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,hr⟩)

private theorem observed_var {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} (shown : Presented g f raw name)
    {v : Nat} (hit : v ∈ (encode g f).vars) : name v ∈ raw.distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hit
  obtain ⟨q,hq,perm⟩ := shown.2 _ (List.mem_map_of_mem hr)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨q,hq,b,perm.mem_iff.mp (List.mem_map_of_mem (f := fun l => (name l.1,l.2)) hl)⟩)

private theorem port_active {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} (shown : Presented g f raw name)
    {s : Site} (hs : s ∈ sites f) : port g name s ∈ raw.distinctVars := by
  apply observed_var shown
  refine CNF.mem_vars.mpr ⟨link g s,List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem hs)),g.port.2,?_⟩
  simp [link,guard]

private theorem interior_active {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f) : interior g name s ⊆ raw.distinctVars := by
  intro v hv
  obtain ⟨t,ht,_,rfl⟩ := interior_iff.mp hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp ht)
  exact observed_var shown (CNF.mem_vars.mpr ⟨r.relabel (freshName g (key s)),
    member_pad hs (List.mem_map_of_mem hr),b,List.mem_map_of_mem (f := fun l => (freshName g (key s) l.1,l.2)) hl⟩)

private theorem row_owner {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} (inj : Function.Injective name)
    (shown : Presented g f raw name) {s : Site} {r : Clause Nat} (hr : r ∈ raw)
    {l : Literal Nat} (hl : l ∈ r) (inside : l.1 ∈ interior g name s) :
    ∃ q ∈ pad g (key s), r.Perm (q.relabel name) := by
  obtain ⟨named,hn,perm⟩ := shown.1 _ hr
  obtain ⟨q,listed,rfl⟩ := List.mem_map.mp hn
  obtain ⟨j,hj,same⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  obtain ⟨t,active,off,atName⟩ := interior_iff.mp inside
  have eq : j.1 = freshName g (key s) t := inj ((congrArg Prod.fst same).trans atName.symm)
  have seen : j.1 ∈ support q := support_mem.mpr ⟨j,hj,rfl⟩
  rcases List.mem_append.mp listed with left | right
  · obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
    have inPad : r.relabel (freshName g (key s)) ∈ pad g (key s) := List.mem_map_of_mem hr
    have namedLit : (freshName g (key s) t,b) ∈ r.relabel (freshName g (key s)) :=
      List.mem_map_of_mem (f := fun l => (freshName g (key s) l.1,l.2)) hb
    have collision := skeleton_pad left inPad (Finset.mem_inter.mpr
      ⟨seen,support_mem.mpr ⟨_,namedLit,eq.symm⟩⟩)
    exact (off (Padding.freshName_injective g (key s) (eq.symm.trans collision))).elim
  · obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp right
    obtain ⟨x,hx,id⟩ := Padding.pad_names hu seen
    have both := Padding.freshName_eq hx (g.range _ (CNF.mem_distinctVars.mp active)) (id.symm.trans eq)
    exact ⟨q,by rwa [both.1] at hu,perm⟩

theorem rename_member_pad {g : Gadget} {name : Nat → Nat} {s : Site} {q : Clause Nat}
    (hr : q ∈ pad g (key s)) {l : Literal Nat} (hl : l ∈ q.relabel name) :
    l.1 ∈ interior g name s ∨ l.1 = port g name s := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  obtain ⟨t,ht,eq⟩ := pad_name_origin hr (support_mem.mpr ⟨j,hj,rfl⟩)
  by_cases same : t = g.port.1
  · exact .inr (by simp [port,localName,eq,same])
  · exact .inl (interior_iff.mpr ⟨t,ht,same,congrArg name eq.symm⟩)

private theorem local_eval {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} (inj : Function.Injective name)
    (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f) (a : Nat → Bool) :
    (localRows raw (interior g name s)).eval a = true ↔ g.formula.eval (a ∘ localName g name s) = true := by
  have evalEq : ((pad g (key s)).relabel name).eval a = g.formula.eval (a ∘ localName g name s) := by
    simp only [pad,CNF.eval_relabel,localName,Function.comp_assoc]
  rw [← evalEq]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,hw,perm⟩ := shown.2 _ (List.mem_map_of_mem (member_pad hs hq))
    obtain ⟨l,hl,off⟩ := atom_of_pad hq
    have mapped := List.mem_map_of_mem (f := fun l => (name l.1,l.2)) hl
    have touches := (rename_member_pad hq mapped).resolve_right (fun same => off (inj same))
    have used := mem_local.mpr ⟨hw,_,perm.mem_iff.mp mapped,touches⟩
    exact (clause_eval_perm perm a).trans ((CNF.eval_eq_true_iff ..).mp model w used)
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨listed,l,hl,seen⟩ := mem_local.mp hr
    obtain ⟨q,hq,perm⟩ := row_owner inj shown listed hl seen
    exact (clause_eval_perm perm a).trans ((CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hq))

private theorem interior_fits {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} (inj : Function.Injective name)
    (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f) {k : Nat} (cap : g.formula.numVars ≤ k) :
    SemanticSupport.NeutralFlood.Fits k raw (port g name s) (interior g name s) := by
  refine ⟨?_,off_port inj s,?_,?_⟩
  · intro empty
    let a : Nat → Bool := fun _ => g.port.2
    have model : (localRows raw (interior g name s)).eval a = true := by
      rw [empty]
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨_,l,_,hit⟩ := mem_local.mp hr
      exact (List.not_mem_nil hit).elim
    have conflict := g.forced _ ((local_eval inj shown hs a).mp model)
    simp [a,Literal.eval] at conflict
  · exact ((List.length_map _).trans_le (List.length_filter_le ..)).trans
      ((CNF.length_distinctVars g.formula).trans_le cap)
  · intro r hr l hl
    obtain ⟨listed,j,hj,seen⟩ := mem_local.mp hr
    obtain ⟨q,hq,perm⟩ := row_owner inj shown listed hj seen
    exact (rename_member_pad hq (perm.mem_iff.mp hl)).imp_right Or.inl

theorem port_pocket {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f)
    {k : Nat} (cap : g.formula.numVars ≤ k) :
    Fits k raw (port g name s) (interior g name s) ∧
      interior g name s ⊆ raw.distinctVars ∧ port g name s ∈ raw.distinctVars ∧
      (pinned raw (port g name s) (interior g name s) (!g.port.2)).Satisfiable ∧
      ¬ (pinned raw (port g name s) (interior g name s) g.port.2).Satisfiable := by
  let v := port g name s
  let ns := interior g name s
  refine ⟨interior_fits inj shown hs cap,interior_active shown hs,port_active shown hs,?_,?_⟩
  · obtain ⟨m,model⟩ := g.live
    classical
    let a : Nat → Bool := Function.extend (localName g name s) m (fun _ => false)
    have extend : a ∘ localName g name s = m := Function.extend_comp (name_inj inj g s) _ _
    have good := (local_eval inj shown hs a).mpr (extend.symm ▸ model)
    have bit : a v = !g.port.2 := by
      have impossible := g.forced m model
      change (m g.port.1 == g.port.2) = false at impossible
      rw [show a v = m g.port.1 from congrFun extend g.port.1]
      cases sign : g.port.2 <;> cases readback : m g.port.1 <;> simp [sign,readback] at impossible ⊢
    refine ⟨a,?_⟩
    change ((localRows raw ns).restrict v (!g.port.2)).eval a = true
    rwa [CNF.eval_restrict_of_eq bit]
  · rintro ⟨a,model⟩
    simp only [SemanticSupport.NeutralFlood.pinned,CNF.eval_restrict] at model
    have bad := g.forced _ ((local_eval inj shown hs _).mp model)
    change (Function.update a v g.port.2 v == g.port.2) = false at bad
    simp at bad

theorem port_is_learned {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f)
    {k : Nat} (cap : g.formula.numVars ≤ k) :
    [(port g name s,!g.port.2)] ∈ learned k raw := by
  obtain ⟨fit,active,seen,yes,no⟩ := port_pocket inj shown hs cap
  exact learns_unit_of_pocket fit active seen _ yes (by simpa only [Bool.not_not] using no)

theorem removes_private_names {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f)
    {k : Nat} (cap : g.formula.numVars ≤ k) :
    ∀ v ∈ interior g name s, v ∉ (trimPockets k raw).vars := by
  let cut := squeeze k raw
  let vr := port g name s
  let pocket := interior g name s
  let active := pocket.filter cut.distinctVars.contains
  have guardKnown : vr ∈ (learned k raw).vars :=
    CNF.mem_vars.mpr ⟨_,port_is_learned inj shown hs cap,!g.port.2,List.mem_cons_self⟩
  have off : vr ∉ cut.vars := SemanticSupport.ForcedFlood.Detach.learned_name_absent guardKnown
  have sizes : active.length ≤ k := (List.length_filter_le ..).trans (interior_fits inj shown hs cap).2.2.1
  have live : active ⊆ cut.distinctVars := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have closed : ∀ r ∈ localRows cut active, ∀ l ∈ r, l.1 ∈ active := by
    intro r hr l hl
    obtain ⟨listed,j,hj,inside⟩ := mem_local.mp hr
    have nonempty : r ≠ [] := List.ne_nil_of_mem hj
    obtain ⟨q,hq,sub⟩ := SemanticSupport.ForcedFlood.Detach.squeeze_origin listed nonempty
    obtain ⟨p,hp,perm⟩ := row_owner inj shown hq (sub.subset hj) (List.mem_filter.mp inside).1
    have reads := rename_member_pad hp (perm.mem_iff.mp (sub.subset hl))
    have seen : l.1 ∈ cut.vars := CNF.mem_vars.mpr ⟨r,listed,l.2,by cases l; exact hl⟩
    exact List.mem_filter.mpr ⟨reads.resolve_right (fun eq => off ((show l.1 = vr from eq) ▸ seen)),
      List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr seen)⟩
  intro v hv endSeen
  cases h : (learned k raw).distinctVars.find? (fun _ => true) with
  | none =>
    have check := List.find?_eq_none.mp h vr (CNF.mem_distinctVars.mpr guardKnown)
    contradiction
  | some u =>
    have hold : u ∉ cut.vars := SemanticSupport.ForcedFlood.Detach.learned_name_absent
      (CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some h))
    have kept : v ∈ (SemanticSupport.ForcedFlood.Detach.peel k cut u).vars := by
      simpa [SemanticSupport.ForcedFlood.Detach.normalize,SemanticSupport.ForcedFlood.Detach.finishSqueeze,
        h,cut] using endSeen
    have still : v ∈ cut.vars := SemanticSupport.ForcedFlood.Detach.peel_vars_of_absent hold kept
    have hit : v ∈ active := List.mem_filter.mpr ⟨hv,List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr still)⟩
    exact SemanticSupport.ForcedFlood.Detach.normalize_removes_closed
      (List.ne_nil_of_mem guardKnown) (List.ne_nil_of_mem hit) live sizes closed v hit endSeen

theorem removes_port {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name) {s : Site} (hs : s ∈ sites f)
    {k : Nat} (cap : g.formula.numVars ≤ k) : port g name s ∉ (trimPockets k raw).vars := by
  have learned := port_is_learned inj shown hs cap
  have gone := SemanticSupport.ForcedFlood.Detach.learned_name_absent
    (CNF.mem_vars.mpr ⟨_,learned,!g.port.2,List.mem_cons_self⟩)
  exact fun present => gone (SemanticSupport.ForcedFlood.Detach.normalize_vars present)

theorem residual_origin {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name) {k : Nat} (cap : g.formula.numVars ≤ k)
    {q : Clause Nat} (inFinal : q ∈ trimPockets k raw) (nonempty : q ≠ []) :
    ∃ r ∈ skeleton g f, ∃ s : Clause Nat, q.Sublist s ∧ s.Perm (r.relabel name) := by
  obtain ⟨s,hs,sub⟩ := SemanticSupport.ForcedFlood.Detach.normalize_origin inFinal nonempty
  obtain ⟨named,hr,perm⟩ := shown.1 _ hs
  obtain ⟨r,fromEncode,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp fromEncode with fromSkeleton | fromPad
  · exact ⟨r,fromSkeleton,s,sub,perm⟩
  · obtain ⟨atSite,listed,inside⟩ := List.mem_flatMap.mp fromPad
    obtain ⟨⟨v,b⟩,ls,eq⟩ := List.exists_cons_of_ne_nil nonempty
    have first : (v,b) ∈ q := eq ▸ List.mem_cons_self
    have hit := rename_member_pad inside (perm.mem_iff.mp (sub.subset first))
    have alive : v ∈ (trimPockets k raw).vars := CNF.mem_vars.mpr ⟨q,inFinal,b,first⟩
    rcases hit with more | border
    · exact (removes_private_names inj shown listed cap v more alive).elim
    · exact (removes_port inj shown listed cap (border ▸ alive)).elim

theorem normalize_source_sat {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f raw name)
    (shape : ∀ r ∈ f, r.length = 3) (k : Nat) :
    (trimPockets k raw).Satisfiable ↔ f.Satisfiable := by
  have transfer {u v : CNF Nat} (given : RowsInto u v) : v.Satisfiable → u.Satisfiable := by
    rintro ⟨a,model⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨s,hs,perm⟩ := given r hr
    exact (clause_eval_perm perm a).trans ((CNF.eval_eq_true_iff ..).mp model s hs)
  have rawEq : raw.Satisfiable ↔ ((encode g f).relabel name).Satisfiable :=
    ⟨transfer shown.2,transfer shown.1⟩
  exact (SemanticSupport.ForcedFlood.Detach.normalize_sat k raw).trans
    (rawEq.trans ((CNF.satisfiable_relabel inj _).trans (encode_exact g shape)))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage
