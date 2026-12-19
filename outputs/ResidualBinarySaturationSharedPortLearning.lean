
import ResidualBinarySaturationSharedScopes

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open Encoding (Site sites core copy reads)
open Encoding.SharedPads (sharedLink sharedPort baseLink)
open Padding (Gadget pad freshName)
open RelationalPorts (Lit moved move_mem pull_mem copy_ne_pad original_ne_pad)
open TwoTerminal (Names localRows mem_local flood)
open SemanticSupport
open SemanticSupport.NeutralFlood (Fits pinned)
open SemanticSupport.ParityCatalog (clause_eval_perm)
open CutScopes (Connected)

set_option maxHeartbeats 2050000

def interior (g : Gadget) (name : Nat → Nat) (c : Nat) : Names :=
  (g.formula.distinctVars.filter (· != g.port.1)).map (atPad g name c)

private theorem interior_iff {g : Gadget} {name : Nat → Nat} {c v : Nat} :
    v ∈ interior g name c ↔ ∃ a ∈ g.formula.distinctVars, a ≠ g.port.1 ∧ atPad g name c a = v := by
  simp [interior,and_assoc]

private theorem interior_off {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name) (c : Nat) :
    atPort g name c ∉ interior g name c := by
  intro hit
  obtain ⟨a,_,ne,eq⟩ := interior_iff.mp hit
  exact ne (Padding.freshName_injective g c (inj eq))

private theorem pad_row_scope {g : Gadget} {name : Nat → Nat} {c : Nat}
    {q : Clause Nat} (hq : q ∈ pad g c) {l : Lit} (hl : l ∈ q.relabel name) :
    l.1 ∈ interior g name c ∨ l.1 = atPort g name c := by
  have found : l.1 ∈ padNames g name c := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact pad_lit hq hp name
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp found
  by_cases same : a = g.port.1
  · exact .inr (by simpa only [same] using eq.symm)
  · exact .inl (interior_iff.mpr ⟨a,ha,same,eq⟩)

private theorem exists_pad_inside {g : Gadget} {c : Nat} {q : Clause Nat} (hq : q ∈ pad g c) :
    ∃ l ∈ q, l.1 ≠ (sharedPort g c).1 := by
  by_contra! all
  have room : (support q).card ≤ 1 := Padding.singleton_cap (sharedPort g c).1 (by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hx
    exact all l hl)
  have many := ((Padding.pad_shape g c).1.1 q hq).2
  omega

private theorem pad_owns_interior {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} (inj : Function.Injective name)
    (view : Presented g paint f raw cs name) {c : Nat} {q : Clause Nat}
    (hq : q ∈ raw) {l : Lit} (hl : l ∈ q) (seen : l.1 ∈ interior g name c) :
    ∃ r ∈ pad g c, q.Perm (r.relabel name) := by
  obtain ⟨r,hr,perm⟩ := image_row view hq
  obtain ⟨a,ha,apart,eq⟩ := interior_iff.mp seen
  have h : (freshName g c a,l.2) ∈ r := pull_mem inj perm (by
    change (l.1,l.2) ∈ q at hl
    simpa only [moved,show name (freshName g c a) = l.1 from eq] using hl)
  cases origin hr with
  | @hub p _ =>
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e | e | e <;> exact (copy_ne_pad g _ _ _ (congrArg Prod.fst e).symm).elim
  | @wire s _ =>
    simp only [sharedLink,baseLink,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with e | e | e
    · exact (copy_ne_pad g _ _ _ (congrArg Prod.fst e).symm).elim
    · exact (original_ne_pad g _ _ _ (congrArg Prod.fst e).symm).elim
    · exact (apart (Padding.freshName_eq (g.range a (CNF.mem_distinctVars.mp ha))
        g.portBound (congrArg Prod.fst e)).2).elim
  | @pocket d p _ inside =>
    obtain ⟨v,range,ident⟩ := Padding.pad_names inside (support_mem.mpr
      ⟨(freshName g c a,l.2),h,rfl⟩)
    have eq := (Padding.freshName_eq (g.range a (CNF.mem_distinctVars.mp ha)) range ident).1
    exact ⟨r,eq.symm ▸ inside,perm⟩

private theorem raw_active {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (view : Presented g paint f raw cs name)
    {c : Nat} (hc : c ∈ cs) {v : Nat} (hv : v ∈ g.formula.vars) : atPad g name c v ∈ raw.distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨q,hq,perm⟩ := raw_row view (pad_mem hc (List.mem_map_of_mem hr))
  have hit := move_mem perm (l := (freshName g c v,b))
    (List.mem_map_of_mem (f := fun l : Lit => (freshName g c l.1,l.2)) hl)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,hit⟩)

private theorem interior_active {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} (view : Presented g paint f raw cs name) {c : Nat} (hc : c ∈ cs) :
    interior g name c ⊆ raw.distinctVars := by
  intro v hv
  obtain ⟨a,ha,_,rfl⟩ := interior_iff.mp hv
  exact raw_active view hc (CNF.mem_distinctVars.mp ha)

private theorem pocket_eval {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {cs : List Nat} {name : Nat → Nat} (inj : Function.Injective name)
    (view : Presented g paint f raw cs name) {c : Nat} (hc : c ∈ cs) (a : Nat → Bool) :
    (localRows raw (interior g name c)).eval a = true ↔
      g.formula.eval (a ∘ atPad g name c) = true := by
  have evalEq : ((pad g c).relabel name).eval a = g.formula.eval (a ∘ atPad g name c) := by
    simp only [pad,CNF.eval_relabel,Function.comp_assoc]
  rw [← evalEq]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,hw,perm⟩ := raw_row view (pad_mem hc hq)
    obtain ⟨l,hl,off⟩ := exists_pad_inside hq
    have padLit := List.mem_map_of_mem (f := fun l : Lit => (name l.1,l.2)) hl
    have inside := (pad_row_scope hq padLit).resolve_right (fun eq => off (inj eq))
    have localUsed := mem_local.mpr ⟨hw,moved name l,move_mem perm hl,inside⟩
    exact (clause_eval_perm perm.symm a).trans ((CNF.eval_eq_true_iff ..).mp model _ localUsed)
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨used,l,hl,inside⟩ := mem_local.mp hr
    obtain ⟨q,hq,perm⟩ := pad_owns_interior inj view used hl inside
    exact (clause_eval_perm perm a).trans ((CNF.eval_eq_true_iff ..).mp model _
      (List.mem_map_of_mem hq))

theorem pocket_fits {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (view : Presented g paint f raw cs name)
    {c : Nat} (hc : c ∈ cs) {k : Nat} (cap : g.formula.numVars ≤ k) :
    Fits k raw (atPort g name c) (interior g name c) := by
  refine ⟨?_,interior_off inj c,?_,?_⟩
  · intro empty
    let a : Nat → Bool := fun _ => g.port.2
    have model : (localRows raw (interior g name c)).eval a = true := by
      rw [empty]
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨_,l,_,hit⟩ := mem_local.mp hr
      exact (List.not_mem_nil hit).elim
    have dead := g.forced _ ((pocket_eval inj view hc a).mp model)
    simp [a,Literal.eval] at dead
  · exact ((List.length_map _).trans_le (List.length_filter_le ..)).trans
      ((CNF.length_distinctVars g.formula).trans_le cap)
  · intro q hq l hl
    obtain ⟨used,t,ht,inside⟩ := mem_local.mp hq
    obtain ⟨r,hr,perm⟩ := pad_owns_interior inj view used ht inside
    exact (pad_row_scope hr (perm.mem_iff.mp hl)).imp_right Or.inl

theorem learns_shared_port {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name) {c : Nat} (hc : c ∈ cs)
    {k : Nat} (cap : g.formula.numVars ≤ k) :
    [(atPort g name c,!g.port.2)] ∈ SemanticSupport.ForcedFlood.Detach.learned k raw := by
  let v := atPort g name c
  let ns := interior g name c
  have active := interior_active view hc
  have portActive := raw_active view hc conn.active
  have fits := pocket_fits inj view hc cap
  have good : (pinned raw v ns (!g.port.2)).Satisfiable := by
    obtain ⟨m,model⟩ := g.live
    classical
    let a := Function.extend (atPad g name c) m (fun _ => false)
    have extend : a ∘ atPad g name c = m :=
      Function.extend_comp (inj.comp (Padding.freshName_injective g c)) _ _
    have ok := (pocket_eval inj view hc a).mpr (extend.symm ▸ model)
    have bit : a v = !g.port.2 := by
      have impossible := g.forced m model
      change (m g.port.1 == g.port.2) = false at impossible
      rw [show a v = m g.port.1 from congrFun extend g.port.1]
      cases sign : g.port.2 <;> cases seen : m g.port.1 <;> simp [sign,seen] at impossible ⊢
    refine ⟨a,?_⟩
    change ((localRows raw ns).restrict v (!g.port.2)).eval a = true
    rwa [CNF.eval_restrict_of_eq bit]
  have bad : ¬ (pinned raw v ns g.port.2).Satisfiable := by
    rintro ⟨a,model⟩
    simp only [pinned,CNF.eval_restrict] at model
    have dead := g.forced _ ((pocket_eval inj view hc _).mp model)
    change (Function.update a v g.port.2 v == g.port.2) = false at dead
    simp at dead
  exact ForcedFlood.learns_unit_of_pocket fits active portActive _ good (by simpa only [Bool.not_not] using bad)

def marks (k : Nat) (f : CNF Nat) : Names :=
  let agenda := ForcedFlood.plans k f
  agenda.flatMap Prod.fst ++ (ForcedFlood.guards agenda).distinctVars

/-- Compute each agenda once and reuse its scopes and its certified guards. -/
def context (k : Nat) (f : CNF Nat) : RelationalPorts.Context :=
  let agenda := ForcedFlood.plans k f
  let stable := ForcedFlood.guards agenda
  (f,agenda.flatMap Prod.fst ++ stable.distinctVars,stable)

theorem interior_marked {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (view : Presented g paint f raw cs name)
    {c : Nat} (hc : c ∈ cs) {k : Nat} (cap : g.formula.numVars ≤ k) :
    interior g name c ⊆ marks k raw := by
  intro v hv
  let p := atPort g name c
  let out := flood k raw (p,p) v
  have portActive : p ∈ raw.distinctVars := by
    exact raw_active view hc (CutScopes.gadget_port_active g)
  have active := interior_active view hc
  obtain ⟨start,_,fit⟩ := ForcedFlood.flood_fits (pocket_fits inj view hc cap) active hv
  have valid : NeutralFlood.layout k raw p out = true := (NeutralFlood.layout_iff ..).mpr fit
  have yes : (ForcedFlood.offer k raw (p,v)).1 = out := by
    change (ForcedFlood.profile k raw p out).1 = out
    simp only [ForcedFlood.profile,valid,ite_true]
  have endpoint : (p,v) ∈ TwoTerminal.endpointPairs raw.distinctVars :=
    List.mem_flatMap.mpr ⟨p,portActive,List.mem_map_of_mem (active hv)⟩
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem endpoint,yes.symm ▸ start⟩

theorem pad_marked {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name) {c : Nat} (hc : c ∈ cs) {k : Nat} (cap : g.formula.numVars ≤ k) :
    padNames g name c ⊆ marks k raw := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  by_cases same : a = g.port.1
  · subst a
    exact List.mem_append_right _ (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨_,learns_shared_port inj conn view hc cap,!g.port.2,List.mem_cons_self ..⟩))
  · exact interior_marked inj view hc cap (interior_iff.mpr ⟨a,ha,same,rfl⟩)

#print axioms learns_shared_port
#print axioms pad_marked

end CanonicalResidual.LocalBinary.SharedAssembly
