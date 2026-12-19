
import ResidualBinarySaturationSharedPortLearning
import ResidualBinarySaturationBufferedProjection

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Encoding (Site sites copy)
open Encoding.SharedPads (sharedPort)
open Padding (Gadget pad)
open RelationalPorts (Lit moved move_mem atOriginal atCopy AssemblyRoles)
open TwoTerminal (Names localRows mem_local flood)
open SemanticSupport
open SemanticSupport.NeutralFlood (Fits pinned)
open CutScopes (Connected)

set_option maxHeartbeats 2050000

private theorem seed_active {raw : CNF Nat} {border seed : Nat}
    (seen : (border,seed) ∈ TwoTerminal.endpointPairs raw.distinctVars) :
    seed ∈ raw.distinctVars := by
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hb
  have ids : v = seed := congrArg Prod.snd eq
  exact ids ▸ hv

private theorem flood_active (k : Nat) {raw : CNF Nat} {border seed : Nat}
    (active : seed ∈ raw.distinctVars) : flood k raw (border,border) seed ⊆ raw.distinctVars := by
  cases k with
  | zero => simpa [flood] using active
  | succ k =>
    unfold flood
    rw [Function.iterate_succ_apply']
    exact TwoTerminal.grow_active ..

private theorem summarize_unit {border v : Nat} {a b bit : Bool}
    (unit : [(v,bit)] ∈ ForcedFlood.summarize border (a,b)) : v = border ∧ a ≠ b := by
  cases a <;> cases b <;> simp_all [ForcedFlood.summarize]

private theorem unit_local_origin {k : Nat} {raw : CNF Nat} {p : Nat × Nat} {v : Nat} {b : Bool}
    (seen : p ∈ TwoTerminal.endpointPairs raw.distinctVars)
    (guardRow : [(v,b)] ∈ (ForcedFlood.offer k raw p).2) :
    ∃ ns : Names, Fits k raw v ns ∧ ns ⊆ raw.distinctVars ∧ v ∈ (localRows raw ns).vars := by
  obtain ⟨border,seed⟩ := p
  let ns := flood k raw (border,border) seed
  have active : ns ⊆ raw.distinctVars := flood_active k (seed_active seen)
  change [(v,b)] ∈ (ForcedFlood.profile k raw border ns).2 at guardRow
  unfold ForcedFlood.profile at guardRow
  split at guardRow
  · rename_i yes
    dsimp only at guardRow
    obtain ⟨same,asymmetric⟩ := summarize_unit guardRow
    subst v
    refine ⟨ns,(NeutralFlood.layout_iff ..).mp yes,active,?_⟩
    by_contra off
    have low : pinned raw border ns false = localRows raw ns := CNF.restrict_eq_self_of_notMem_vars off
    have high : pinned raw border ns true = localRows raw ns := CNF.restrict_eq_self_of_notMem_vars off
    exact asymmetric (by rw [low,high])
  · contradiction

private theorem scope_local_origin {k : Nat} {raw : CNF Nat} {p : Nat × Nat} {v : Nat}
    (seen : p ∈ TwoTerminal.endpointPairs raw.distinctVars)
    (touched : v ∈ (ForcedFlood.offer k raw p).1) :
    ∃ border ns, Fits k raw border ns ∧ ns ⊆ raw.distinctVars ∧ v ∈ (localRows raw ns).vars := by
  obtain ⟨border,seed⟩ := p
  let ns := flood k raw (border,border) seed
  have active : ns ⊆ raw.distinctVars := flood_active k (seed_active seen)
  change v ∈ (ForcedFlood.profile k raw border ns).1 at touched
  unfold ForcedFlood.profile at touched
  split at touched
  · rename_i yes
    have hit : v ∈ ns := touched
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (active hit))
    exact ⟨border,ns,(NeutralFlood.layout_iff ..).mp yes,active,CNF.mem_vars.mpr
      ⟨r,mem_local.mpr ⟨hr,(v,b),hl,hit⟩,b,hl⟩⟩
  · contradiction

theorem marks_only_pad {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (good : Separated f paint) (view : Presented g paint f raw cs name)
    (cover : ∀ s ∈ sites f, paint s ∈ cs) {k : Nat} (cap : k ≤ g.formula.numVars)
    {v : Nat} (inMarks : v ∈ marks k raw) : ∃ c ∈ cs, v ∈ padNames g name c := by
  have go {border ns} (fit : Fits k raw border ns) (active : ns ⊆ raw.distinctVars)
      (used : v ∈ (localRows raw ns).vars) : ∃ c ∈ cs, v ∈ padNames g name c := by
    obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp used
    obtain ⟨c,hc,r,hr,perm⟩ := local_rows_from_pad inj conn good view cover cap fit active hq
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hb)
    have ids : name l.1 = v := congrArg Prod.fst eq
    exact ⟨c,hc,ids ▸ pad_lit hr hl name⟩
  rcases List.mem_append.mp inMarks with interior | guard
  · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp interior
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp hq
    obtain ⟨_,_,fit,active,used⟩ := scope_local_origin seen h
    exact go fit active used
  · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp guard)
    rcases ForcedFlood.guard_row_kind hr with none | ⟨l,_,rfl⟩
    · rw [none] at hl
      contradiction
    · obtain rfl := List.mem_singleton.mp hl
      obtain ⟨q,hq,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
      obtain ⟨p,seen,rfl⟩ := List.mem_map.mp hq
      obtain ⟨_,fit,active,used⟩ := unit_local_origin seen member
      exact go fit active used

theorem marks_exact {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (good : Separated f paint) (view : Presented g paint f raw cs name)
    (cover : ∀ s ∈ sites f, paint s ∈ cs) (v : Nat) :
    v ∈ marks g.formula.numVars raw ↔ ∃ c ∈ cs, v ∈ padNames g name c :=
  ⟨marks_only_pad inj conn good view cover le_rfl,
    fun ⟨_,hc,h⟩ => pad_marked inj conn view hc le_rfl h⟩

theorem discover_roles {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g) (good : Separated f paint)
    (view : Presented g paint f raw cs name) (cover : ∀ s ∈ sites f, paint s ∈ cs) :
    AssemblyRoles g paint f raw cs name (marks g.formula.numVars raw) g.formula.numVars := by
  refine ⟨?_,?_,?_,?_,?_,negative_owner inj view⟩
  · intro v hit
    obtain ⟨c,_,used⟩ := marks_only_pad inj conn good view cover le_rfl hit
    obtain ⟨a,_,eq⟩ := List.mem_map.mp used
    exact RelationalPorts.original_ne_pad g _ _ _ (inj eq.symm)
  · intro s _ hit
    obtain ⟨c,_,used⟩ := marks_only_pad inj conn good view cover le_rfl hit
    obtain ⟨a,_,eq⟩ := List.mem_map.mp used
    exact RelationalPorts.copy_ne_pad g _ _ _ (inj eq.symm)
  · intro s hs
    exact pad_marked inj conn view (cover s hs) le_rfl
      (List.mem_map_of_mem (CNF.mem_distinctVars.mpr conn.active))
  · intro s hs
    exact learns_shared_port inj conn view (cover s hs) le_rfl
  · intro c hc r q hr perm
    have nonempty : r ≠ [] := by
      intro empty
      have len := ((Padding.pad_shape g c).1.1 r hr).1
      simp [empty] at len
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil r nonempty
    exact ⟨moved name x,move_mem perm hx,pad_marked inj conn view hc le_rfl (pad_lit hr hx name)⟩

/-- A cut of one wire still leaves a shared port joined to a sibling copy.
    This is the precise separation test that the one-row route loses. -/
theorem one_wire_cut_keeps_copy {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    {name : Nat → Nat} (inj : Function.Injective name) {s t : Site} (hs : s ∈ sites f)
    (ht : t ∈ sites f) (diff : s ≠ t) (same : paint s = paint t)
    {removed other : Clause Nat} (q1 : removed.Perm ((Encoding.SharedPads.sharedLink g paint s).relabel name))
    (q2 : other.Perm ((Encoding.SharedPads.sharedLink g paint t).relabel name)) (there : other ∈ raw)
    {ns : Names} (closed : CutScopes.Closed (CutScopes.cut raw removed) ns)
    (port : atPort g name (paint s) ∈ ns) : atCopy name t ∈ ns := by
  have member : (copy t,false) ∈ Encoding.SharedPads.sharedLink g paint t := by
    simp [Encoding.SharedPads.sharedLink,Encoding.SharedPads.baseLink]
  have off : (atCopy name t,false) ∉ removed := by
    intro hit
    have seen : (copy t,false) ∈ Encoding.SharedPads.sharedLink g paint s :=
      RelationalPorts.pull_mem inj q1 hit
    simp only [Encoding.SharedPads.sharedLink,Encoding.SharedPads.baseLink,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h
    · exact diff (RelationalPorts.copy_injective_on ht hs (congrArg Prod.fst h)).symm
    · exact RelationalPorts.original_ne_copy _ _ (congrArg Prod.fst h).symm
    · exact RelationalPorts.copy_ne_pad g _ _ _ (congrArg Prod.fst h)
  have survives := CutScopes.cut_used there
    ⟨(atCopy name t,false),move_mem q2 member,off⟩
  exact CutScopes.extend_scope closed survives q2
    (a := sharedPort g (paint t)) (by simp [Encoding.SharedPads.sharedLink,Encoding.SharedPads.baseLink])
    member (same ▸ port)

#print axioms one_wire_cut_keeps_copy
#print axioms marks_exact
#print axioms discover_roles

end CanonicalResidual.LocalBinary.SharedAssembly
