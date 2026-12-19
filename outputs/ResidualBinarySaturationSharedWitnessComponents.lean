
import ResidualBinarySaturationSharedWitnessBits

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Encoding (Site sites site_mem core copy)
open Encoding.SharedPads (palette sharedLink baseLink)
open Padding (Gadget pad freshName)
open RelationalPorts (Lit moved move_mem AssemblyRoles)
open CutScopes (Connected Closed)
open TwoTerminal (Names localRows mem_local flood)

set_option maxHeartbeats 1900000

def insideRows (f : CNF Nat) (marked : Names) : CNF Nat :=
  f.filter (fun r => r.all (fun l => marked.contains l.1))

def component (k : Nat) (f : CNF Nat) (v : Nat) : Names :=
  f.distinctVars.filter (flood k f (v,v) v).contains

def components (k : Nat) (f : CNF Nat) : List Names :=
  (f.distinctVars.map (component k f)).dedup

def insideTruth (k : Nat) (f : CNF Nat) : Names :=
  (components k f).flatMap (fun ns => localTruth k (localRows f ns) ns)

private theorem pad_present {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name) {k : Nat} (cap : g.formula.numVars ≤ k)
    {c : Nat} (hc : c ∈ cs) {r : Clause Nat} (hr : r ∈ pad g c) :
    ∃ q ∈ insideRows raw (marks k raw), q.Perm (r.relabel name) := by
  obtain ⟨q,hq,perm⟩ := raw_row view (pad_mem hc hr)
  refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,perm⟩
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  have ids : name t.1 = l.1 := congrArg Prod.fst eq
  exact List.contains_iff_mem.mpr (ids ▸ pad_marked inj conn view hc cap (pad_lit hr ht name))

private theorem inside_origin {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (view : Presented g paint f raw cs name)
    {k : Nat} (role : AssemblyRoles g paint f raw cs name (marks k raw) k)
    {q : Clause Nat} (hq : q ∈ insideRows raw (marks k raw)) :
    ∃ c ∈ cs, ∃ r ∈ pad g c, q.Perm (r.relabel name) := by
  obtain ⟨inRaw,inside⟩ := List.mem_filter.mp hq
  obtain ⟨r,hr,viewed⟩ := image_row view inRaw
  cases origin hr with
  | @hub p hp =>
    have used := move_mem viewed (l := (copy (p,0),true)) (List.mem_cons_self ..)
    have site : (p,0) ∈ sites f := (site_mem (s := (p,0))).mpr ⟨hp,by change 0 < 3; decide⟩
    exact (role.copy_off (p,0) site (List.contains_iff_mem.mp (List.all_eq_true.mp inside _ used))).elim
  | @wire s hs =>
    have used := move_mem viewed (l := (copy s,false)) (by simp [sharedLink,baseLink])
    exact (role.copy_off s hs (List.contains_iff_mem.mp (List.all_eq_true.mp inside _ used))).elim
  | @pocket c p hc hp => exact ⟨c,hc,r,hp,viewed⟩

private theorem colours_disjoint {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name)
    {a b x : Nat} (ha : x ∈ padNames g name a) (hb : x ∈ padNames g name b) : a = b := by
  obtain ⟨u,hu,first⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,second⟩ := List.mem_map.mp hb
  exact (Padding.freshName_eq (g.range u (CNF.mem_distinctVars.mp hu))
    (g.range v (CNF.mem_distinctVars.mp hv)) (inj (first.trans second.symm))).1

private theorem rows_at_colour {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (view : Presented g paint f raw cs name)
    {k : Nat} (role : AssemblyRoles g paint f raw cs name (marks k raw) k)
    {c : Nat} {r : Clause Nat} (hr : r ∈ insideRows raw (marks k raw))
    {l : Lit} (hl : l ∈ r) (inside : l.1 ∈ padNames g name c) :
    ∃ q ∈ pad g c,r.Perm (q.relabel name) := by
  obtain ⟨d,hd,q,hq,perm⟩ := inside_origin view role hr
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  have ids : name p.1 = l.1 := congrArg Prod.fst eq
  have col := colours_disjoint inj inside (ids ▸ pad_lit hq hp name)
  exact ⟨q,col.symm ▸ hq,perm⟩

private theorem pad_all_active {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name) {k : Nat} (cap : g.formula.numVars ≤ k)
    {c : Nat} (hc : c ∈ cs) : padNames g name c ⊆ (insideRows raw (marks k raw)).distinctVars := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hx)
  obtain ⟨q,hq,perm⟩ := pad_present inj conn view cap hc (List.mem_map_of_mem hr)
  have hit := move_mem perm (l := (freshName g c x,b))
    (List.mem_map_of_mem (f := fun l : Lit => (freshName g c l.1,l.2)) hl)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,hit⟩)

private theorem all_from_seed {g : Gadget} (conn : Connected g) {ns : Names}
    (closure : Closed g.formula ns) {v : Nat} (active : v ∈ g.formula.vars) (seed : v ∈ ns) :
    g.formula.vars ⊆ ns := by
  by_cases port : g.port.1 ∈ ns
  · exact conn.reaches ns port closure
  · let rest := g.formula.distinctVars.filter (fun v => !ns.contains v)
    have portIn : g.port.1 ∈ rest := by
      exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr conn.active,by simpa using port⟩
    have closed : Closed g.formula rest := by
      intro r hr l hl origin t ht
      have away : l.1 ∉ ns := by simpa using (List.mem_filter.mp origin).2
      refine List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
        ⟨r,hr,t.2,by cases t; exact ht⟩),?_⟩
      have off : t.1 ∉ ns := fun hit => away (closure r hr t ht hit l hl)
      simpa using off
    have no : v ∉ ns := by simpa using (List.mem_filter.mp (conn.reaches rest portIn closed active)).2
    exact (no seed).elim

private theorem component_reads_pad {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name) {k : Nat} (cap : g.formula.numVars ≤ k)
    (role : AssemblyRoles g paint f raw cs name (marks k raw) k)
    {c : Nat} (hc : c ∈ cs) {v : Nat} (hv : v ∈ padNames g name c) :
    component k (insideRows raw (marks k raw)) v =
      (insideRows raw (marks k raw)).distinctVars.filter (padNames g name c).contains := by
  let h := insideRows raw (marks k raw)
  let names := padNames g name c
  let out := flood k h (v,v) v
  have active := pad_all_active inj conn view cap hc
  have full : TwoTerminal.Closed h (v,v) names := by
    intro q hq l hl
    obtain ⟨inH,t,ht,near⟩ := mem_local.mp hq
    obtain ⟨r,hr,perm⟩ := rows_at_colour inj view role inH ht near
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
    have ids : name u.1 = l.1 := congrArg Prod.fst eq
    exact .inl (ids ▸ pad_lit hr hu name)
  have within : out ⊆ names := TwoTerminal.flood_least full hv
  have len : names.length ≤ k :=
    (List.length_map _).trans_le ((CNF.length_distinctVars g.formula).trans_le cap)
  have size : names.toFinset.card ≤ k + ([v] : Names).toFinset.card :=
    (List.toFinset_card_le names).trans (len.trans (Nat.le_add_right ..))
  have initial : ([v] : Names) ⊆ names := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact hv
  have startActive : ([v] : Names) ⊆ h.distinctVars := fun _ hx => active (initial hx)
  have closed : TwoTerminal.Closed h (v,v) out :=
    TwoTerminal.grow_enough full k [v] initial startActive size
  have grows (n : Nat) : v ∈ (TwoTerminal.grow h (v,v))^[n] [v] := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have sub : (TwoTerminal.grow h (v,v))^[n] [v] ⊆ h.distinctVars := by
        cases n with
        | zero => exact startActive
        | succ m =>
          rw [Function.iterate_succ_apply']
          exact TwoTerminal.grow_active ..
      exact TwoTerminal.grow_keeps sub ih
  have start : v ∈ out := grows k
  let pull := g.formula.distinctVars.filter (fun x => out.contains (atPad g name c x))
  have pullClosed : Closed g.formula pull := by
    intro q hq l hl hit t ht
    obtain ⟨r,hr,perm⟩ := pad_present inj conn view cap hc (List.mem_map_of_mem hq)
    let z (l : Lit) := (freshName g c l.1,l.2)
    have u := move_mem perm (l := z l) (List.mem_map_of_mem (f := z) hl)
    have w := move_mem perm (l := z t) (List.mem_map_of_mem (f := z) ht)
    have already := List.contains_iff_mem.mp (List.mem_filter.mp hit).2
    have next := closed r (mem_local.mpr ⟨hr,moved name (z l),u,already⟩) _ w
    have read : atPad g name c t.1 ∈ out := by
      rcases next with ready | edge
      · exact ready
      · have id : atPad g name c t.1 = v := edge.elim id id
        exact id.symm ▸ start
    exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,t.2,by cases t; exact ht⟩),
      List.contains_iff_mem.mpr read⟩
  obtain ⟨seed,hs,seedEq⟩ := List.mem_map.mp hv
  have seedIn : seed ∈ pull := List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr (seedEq.symm ▸ start)⟩
  have reaches := all_from_seed conn pullClosed (CNF.mem_distinctVars.mp hs) seedIn
  have back : names ⊆ out := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp (reaches (CNF.mem_distinctVars.mp hu))).2
  unfold component
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr ⟨fun yes => List.contains_iff_mem.mpr (within (List.contains_iff_mem.mp yes)),
    fun yes => List.contains_iff_mem.mpr (back (List.contains_iff_mem.mp yes))⟩

private theorem component_inside {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name) {k : Nat} (cap : g.formula.numVars ≤ k)
    (role : AssemblyRoles g paint f raw cs name (marks k raw) k)
    {c : Nat} (hc : c ∈ cs) {v : Nat} (hv : v ∈ padNames g name c) :
    ∀ x, x ∈ component k (insideRows raw (marks k raw)) v ↔ x ∈ padNames g name c := by
  intro x
  rw [component_reads_pad inj conn view cap role hc hv,List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨pad_all_active inj conn view cap hc h,h⟩⟩

theorem inside_model {g : Gadget} {paint : Site → Nat} {f raw : CNF Nat} {cs : List Nat}
    {name : Nat → Nat} (inj : Function.Injective name) (conn : Connected g)
    (view : Presented g paint f raw cs name)
    (role : AssemblyRoles g paint f raw cs name (marks g.formula.numVars raw) g.formula.numVars) :
    let k := g.formula.numVars
    let h := insideRows raw (marks k raw)
    modelEval h (insideTruth k h) = true ∧ insideTruth k h ⊆ marks k raw := by
  let k := g.formula.numVars
  let h := insideRows raw (marks k raw)
  let scope v := component k h v
  have seed_at {v : Nat} (hv : v ∈ h.distinctVars) : ∃ c ∈ cs,v ∈ padNames g name c := by
    obtain ⟨r,hr,b,ht⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    obtain ⟨c,hc,q,hq,perm⟩ := inside_origin view role hr
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (perm.mem_iff.mp ht)
    have id : name t.1 = v := congrArg Prod.fst eq
    exact ⟨c,hc,id ▸ pad_lit hq ht name⟩
  have same (c : Nat) (hc : c ∈ cs) {x : Nat} (hx : x ∈ padNames g name c) :
      ∀ y, y ∈ scope x ↔ y ∈ padNames g name c :=
    component_inside inj conn view le_rfl role hc hx
  have assignment {v : Nat} {c : Nat} (hc : c ∈ cs) (hv : v ∈ padNames g name c) :
      modelEval (localRows h (scope v)) (localTruth k (localRows h (scope v)) (scope v)) = true := by
    have eq := same c hc hv
    have size : (scope v).length ≤ k := by
      have unique : (scope v).Nodup := (CNF.nodup_distinctVars h).filter _
      rw [← List.toFinset_card_of_nodup unique]
      have subset : (scope v).toFinset ⊆ (padNames g name c).toFinset := fun _ x =>
        List.mem_toFinset.mpr ((eq _).mp (List.mem_toFinset.mp x))
      exact (Finset.card_le_card subset).trans ((List.toFinset_card_le _).trans
        (by rw [List.length_map,CNF.length_distinctVars]))
    have used : (localRows h (scope v)).vars ⊆ scope v := by
      intro w hw
      obtain ⟨q,hq,b,hw⟩ := CNF.mem_vars.mp hw
      obtain ⟨inH,l,hl,near⟩ := mem_local.mp hq
      obtain ⟨r,hr,perm⟩ := rows_at_colour inj view role inH hl ((eq _).mp near)
      obtain ⟨t,ht,ident⟩ := List.mem_map.mp (perm.mem_iff.mp hw)
      have id : name t.1 = w := congrArg Prod.fst ident
      exact (eq _).mpr (id ▸ pad_lit hr ht name)
    have sat : (localRows h (scope v)).Satisfiable := by
      obtain ⟨a,model⟩ := (CNF.satisfiable_relabel inj (pad g c)).mpr
        ((CNF.satisfiable_relabel (Padding.freshName_injective g c) g.formula).mpr g.live)
      refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      obtain ⟨inH,l,hl,near⟩ := mem_local.mp hr
      obtain ⟨q,hq,perm⟩ := rows_at_colour inj view role inH hl ((eq _).mp near)
      exact (SemanticSupport.ParityCatalog.clause_eval_perm perm a).trans
        ((CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hq))
    exact localTruth_complete size used sat
  constructor
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨c,hc,q,hq,perm⟩ := inside_origin view role hr
    have noEmpty : q ≠ [] := by
      intro eq
      have len := ((Padding.pad_shape g c).1.1 q hq).1
      simp [eq] at len
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil q noEmpty
    let v := name w.1
    have seed := pad_lit hq hw name
    have active := pad_all_active inj conn view le_rfl hc seed
    have reg : scope v ∈ components k h := List.mem_dedup.mpr (List.mem_map_of_mem active)
    have localUsed := mem_local.mpr ⟨hr,moved name w,move_mem perm hw,(same c hc seed _).mpr seed⟩
    have model := (CNF.eval_eq_true_iff ..).mp (assignment hc seed) r localUsed
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
    obtain ⟨b,hb,ident⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
    have id : name b.1 = l.1 := congrArg Prod.fst ident
    have inColor : l.1 ∈ padNames g name c := id ▸ pad_lit hq hb name
    have follow : (insideTruth k h).contains l.1 =
        (localTruth k (localRows h (scope v)) (scope v)).contains l.1 := by
      rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
      constructor
      · intro hit
        obtain ⟨ns,hs,used⟩ := List.mem_flatMap.mp hit
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
        obtain ⟨d,hd,near⟩ := seed_at hu
        have inD := (same d hd near _).mp (localTruth_subset k (localRows h (scope u)) (scope u) used)
        obtain rfl := colours_disjoint inj inColor inD
        have both := (component_reads_pad inj conn view le_rfl role hc near).trans
          (component_reads_pad inj conn view le_rfl role hc seed).symm
        have ids : scope u = scope v := both
        rw [← ids]
        exact used
      · intro used
        exact List.mem_flatMap.mpr ⟨scope v,reg,used⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,follow.trans yes⟩
  · intro x hx
    obtain ⟨ns,hs,used⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    obtain ⟨c,hc,seed⟩ := seed_at hv
    exact pad_marked inj conn view hc le_rfl
      ((same c hc seed _).mp (localTruth_subset k (localRows h (scope v)) (scope v) used))

#print axioms inside_model

end CanonicalResidual.LocalBinary.SharedAssembly
