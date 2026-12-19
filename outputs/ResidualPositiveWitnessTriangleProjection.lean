import ResidualPositiveWitnessTriangleShape

/-! Each detected component is one surviving source clause with its private witness links. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open LinearEncoding (Indexed original)
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence (inside_eligible occurrence_unique matching_lift board)
open TwoTerminal.SignedIncidence.Components (catalogue discover discover_mem catalogue_closed
  block_walk hop seed_hit compileWith)
open TwoTerminal.SignedIncidence.Component (exteriorClause)
open TwoTerminal.SignedIncidence.PositiveWitness (target_exact)
open PhaseJoin.Cofactor
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched)

set_option maxHeartbeats 900000
attribute [local irreducible] prepared

local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets
local notation "projectPart" => TwoTerminal.SignedIncidence.Component.project

private abbrev job (g : Gadget) (cap : Nat) (f : CNF Nat) : Trim.Query :=
  (prepared g cap f,marked (prepared g cap f))

private theorem target_odd {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {v : Nat} (hit : v ∈ marked (prepared g cap f)) : v % 2 = 1 := by
  obtain ⟨s,_,rfl,_⟩ := (live_copies_exact fits).mp hit
  exact copies_odd s

private theorem internal_link_literal {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {s : Site} {l : Literal Nat} (hit : l ∈ bareLink s) (internal : l.1 ∈ marked (prepared g cap f)) :
    l = (copy s,false) := by
  rcases List.mem_cons.mp hit with yes | tail
  · exact yes
  · have eq := List.mem_singleton.mp tail
    have impossible := target_odd fits internal
    rw [eq,source_even] at impossible
    contradiction

private theorem chosen_neighbors {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {head row : Clause Nat} (headIn : head ∈ prepared g cap f) (rowIn : row ∈ prepared g cap f)
    {v w : Nat} (onHead : (v,true) ∈ head)
    (vOn : v ∈ marked (prepared g cap f)) (wOn : w ∈ marked (prepared g cap f))
    {a b : Bool} (first : (v,a) ∈ row) (second : (w,b) ∈ row) : (w,true) ∈ head := by
  rcases prepared_row_shape fits rowIn with empty | ⟨p,_,shape⟩ | ⟨s,_,shape⟩
  · simp [empty] at first
  · have fv : (v,a) ∈ core p := by rw [shape] at first; exact (List.mem_filter.mp first).1
    have fw : (w,b) ∈ core p := by rw [shape] at second; exact (List.mem_filter.mp second).1
    obtain ⟨_,_,c⟩ := core_slot fv
    obtain ⟨_,_,d⟩ := core_slot fw
    have aTrue : a = true := congrArg Prod.snd c
    have bTrue : b = true := congrArg Prod.snd d
    have both := occurrence_unique (inside_eligible (target_exact.mp vOn).1 true) rowIn headIn
      (aTrue ▸ first) onHead
    exact both ▸ (bTrue ▸ second)
  · have lv := internal_link_literal fits (shape ▸ first) vOn
    have lw := internal_link_literal fits (shape ▸ second) wOn
    have same : v = w := (congrArg Prod.fst lv).trans (congrArg Prod.fst lw).symm
    exact same ▸ onHead

structure Center (g : Gadget) (cap : Nat) (f : CNF Nat) (part : Names) where
  rowIndex : Indexed
  source : rowIndex ∈ f.zipIdx
  head : Clause Nat
  present : head ∈ prepared g cap f
  slots : ∀ l ∈ head, ∃ j < 3,l = (copy (rowIndex,j),true)
  boundary : ∀ v : Nat,v ∈ part ↔ (v,true) ∈ head

theorem block_center {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {part : Names} (seen : part ∈ discover (job g cap f)) : Nonempty (Center g cap f part) := by
  let q := job g cap f
  have chart : part ∈ catalogue q := discover_mem.mp seen
  obtain ⟨root,active,label⟩ := Blocks.block_cases chart
  have inPart : root ∈ part := label ▸ seed_hit active
  obtain ⟨s,hs,eq,live⟩ := (live_copies_exact fits).mp (Blocks.mem_active.mp active).2
  obtain ⟨r,hr,atRoot⟩ := prepared_both g cap f root live true
  have slots (l : Literal Nat) (hit : l ∈ r) : ∃ j < 3,l = (copy (s.1,j),true) :=
    copy_positive_slots fits hs hr (eq ▸ atRoot) hit
  have listed := (site_mem.mp hs).1
  have chooseName {v : Nat} (atRow : (v,true) ∈ r) : v ∈ q.2 := by
    obtain ⟨j,hj,same⟩ := slots _ atRow
    exact (live_copies_exact fits).mpr ⟨(s.1,j),site_mem.mpr ⟨listed,hj⟩,
      congrArg Prod.fst same,CNF.mem_vars.mpr ⟨r,hr,true,atRow⟩⟩
  have localHead : r ∈ localRows q.1 part := mem_local.mpr ⟨hr,(root,true),atRoot,inPart⟩
  have connected {v : Nat} (chain : Relation.ReflTransGen (hop q) root v) : (v,true) ∈ r := by
    induction chain with
    | refl => exact atRoot
    | tail _ next previous =>
      obtain ⟨liveEnd,row,inQ,⟨a,first⟩,⟨b,second⟩⟩ := next
      exact chosen_neighbors fits hr inQ previous (chooseName previous) (Blocks.mem_active.mp liveEnd).2 first second
  exact ⟨⟨s.1,listed,r,hr,slots,fun v =>
    ⟨fun h => connected (block_walk active label h),
      fun h => catalogue_closed chart r localHead (v,true) h (chooseName h)⟩⟩⟩

private theorem block_scope {g : Gadget} {cap : Nat} {f : CNF Nat} {part : Names}
    (seen : part ∈ discover (job g cap f)) {v : Nat} (live : v ∈ part) : v ∈ marked (prepared g cap f) :=
  (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp seen) live)).2

private theorem center_local {g : Gadget} {cap : Nat} {f : CNF Nat} {part : Names}
    (seen : part ∈ discover (job g cap f)) (c : Center g cap f part) :
    c.head ∈ localRows (prepared g cap f) part := by
  obtain ⟨root,active,label⟩ := Blocks.block_cases (discover_mem.mp seen)
  have atPart : root ∈ part := label ▸ seed_hit active
  exact mem_local.mpr ⟨c.present,(root,true),(c.boundary root).mp atPart,atPart⟩

private theorem relay_survives {g : Gadget} {cap : Nat} {f : CNF Nat}
    (fits : g.formula.numVars ≤ cap) {s : Site} (listed : s ∈ sites f)
    {r : Clause Nat} (present : r ∈ prepared g cap f) (hit : (copy s,true) ∈ r) :
    bareLink s ∈ prepared g cap f := by
  obtain ⟨q,hq,off⟩ := prepared_both g cap f (copy s) (CNF.mem_vars.mpr ⟨r,present,true,hit⟩) false
  rw [← copy_negative_owner fits listed hq off]
  exact hq

private theorem block_no_match {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {part : Names} (seen : part ∈ discover (job g cap f)) (c : Center g cap f part) :
    matched (board (localRows (prepared g cap f) part) part) = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨a,_,model⟩ := matching_lift found (fun _ => false)
  obtain ⟨l,hit,inside,value⟩ := model c.head (center_local seen c)
  obtain ⟨j,jFits,rfl⟩ := c.slots l hit
  let s : Site := (c.rowIndex,j)
  have localRelay : bareLink s ∈ localRows (prepared g cap f) part :=
    mem_local.mpr ⟨relay_survives fits (site_mem.mpr ⟨c.source,jFits⟩) c.present hit,
      (copy s,false),List.mem_cons_self,inside⟩
  obtain ⟨k,read,internal,starts⟩ := model _ localRelay
  have relay := internal_link_literal fits read (block_scope seen internal)
  rw [relay] at starts
  exact Bool.false_ne_true (starts.symm.trans value)

theorem block_projects_source {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    {part : Names} (seen : part ∈ discover (job g cap f)) (c : Center g cap f part) :
    ∃ out : Clause Nat, projectPart (localRows (prepared g cap f) part) part = [out] ∧ out.Nodup ∧
      ∀ l : Literal Nat, l ∈ out ↔ ∃ j < 3,(copy (c.rowIndex,j),true) ∈ c.head ∧
        l = (original (reads (c.rowIndex,j)).1,(reads (c.rowIndex,j)).2) := by
  let F := prepared g cap f
  let out := exteriorClause (localRows F part) part
  have no := block_no_match fits seen c
  refine ⟨out,?_,List.nodup_dedup _,?_⟩
  · rw [TwoTerminal.SignedIncidence.Component.project,ite_eq_right (by simp [no])]
  intro l
  change l ∈ exteriorClause (localRows F part) part ↔ _
  simp only [F,exteriorClause,List.mem_dedup,List.mem_filter,List.mem_flatten,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨row,hrow,hit⟩,outside⟩
    obtain ⟨present,k,read,onPart⟩ := mem_local.mp hrow
    have chosen := block_scope seen onPart
    rcases prepared_row_shape fits present with empty | ⟨p,_,shape⟩ | ⟨s,listed,shape⟩
    · rw [empty] at hit
      exact (List.not_mem_nil hit).elim
    · have positive : k.2 = true := by
        obtain ⟨_,_,eq⟩ := core_slot (List.mem_filter.mp (shape ▸ read)).1
        exact congrArg Prod.snd eq
      have root : (k.1,true) ∈ row := by
        rw [← positive,Prod.eta]
        exact read
      have same := occurrence_unique (inside_eligible (target_exact.mp chosen).1 true) present c.present
        root ((c.boundary _).mp onPart)
      have lHead := same ▸ hit
      obtain ⟨_,_,eq⟩ := c.slots l lHead
      have trueLit : (l.1,true) ∈ c.head := by
        have bit : l.2 = true := congrArg Prod.snd eq
        rw [← bit,Prod.eta]
        exact lHead
      exact (outside (List.contains_iff_mem.mpr ((c.boundary _).mpr trueLit))).elim
    · have copyEq := internal_link_literal fits (shape ▸ read) chosen
      have sameCopy : k.1 = copy s := congrArg Prod.fst copyEq
      have copyIn : copy s ∈ part := sameCopy ▸ onPart
      have onHead := (c.boundary _).mp copyIn
      obtain ⟨j,hj,same⟩ := c.slots (copy s,true) onHead
      have siteEq := copies_distinct listed (site_mem.mpr ⟨c.source,hj⟩) (congrArg Prod.fst same)
      have suffix : l = (original (reads s).1,(reads s).2) := by
        have lit := shape ▸ hit
        rcases List.mem_cons.mp lit with first | second
        · have eq : l.1 = copy s := congrArg Prod.fst first
          exact (outside (List.contains_iff_mem.mpr (eq.symm ▸ copyIn))).elim
        · exact List.mem_singleton.mp second
      exact ⟨j,hj,siteEq ▸ onHead,siteEq ▸ suffix⟩
  · rintro ⟨j,hj,headOn,rfl⟩
    let s : Site := (c.rowIndex,j)
    have onPart : copy s ∈ part := (c.boundary _).mpr headOn
    have atRow := relay_survives fits (site_mem.mpr ⟨c.source,hj⟩) c.present headOn
    have notChosen : original (reads s).1 ∉ part := by
      intro live
      have odd := target_odd fits (block_scope seen live)
      rw [source_even] at odd
      contradiction
    exact ⟨⟨bareLink s,mem_local.mpr ⟨atRow,(copy s,false),List.mem_cons_self,onPart⟩,
      List.mem_cons_of_mem _ List.mem_cons_self⟩,fun hit => notChosen (List.contains_iff_mem.mp hit)⟩

def collapsed (g : Gadget) (cap : Nat) (f : CNF Nat) : CNF Nat :=
  TwoTerminal.SignedIncidence.PositiveWitness.project (prepared g cap f)

theorem collapsed_row_source {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    (three : ∀ s ∈ f,s.length = 3) {r : Clause Nat} (seen : r ∈ collapsed g cap f) :
    r = [] ∨ ∃ s ∈ f,r.Nodup ∧ r ⊆ s.relabel original := by
  change r ∈ compileWith (job g cap f) at seen
  rcases List.mem_append.mp seen with external | projected
  · apply Or.inl
    by_contra! nonempty
    obtain ⟨hr,away⟩ := TwoTerminal.mem_outside.mp external
    obtain ⟨l,hit,chosen⟩ := nonempty_touches_witness fits hr nonempty
    exact away l hit chosen
  · obtain ⟨part,listed,localRow⟩ := List.mem_flatMap.mp projected
    obtain ⟨c⟩ := block_center fits listed
    obtain ⟨out,eq,unique,decoded⟩ := block_projects_source fits listed c
    rw [eq] at localRow
    obtain rfl := List.mem_singleton.mp localRow
    have source := List.fst_mem_of_mem_zipIdx c.source
    refine .inr ⟨c.rowIndex.1,source,unique,fun l hl => ?_⟩
    obtain ⟨j,hj,_,rfl⟩ := (decoded l).mp hl
    have slot : j < c.rowIndex.1.length := (three _ source).symm ▸ hj
    have lit : reads (c.rowIndex,j) ∈ c.rowIndex.1 := by rw [reads_get slot]; exact List.getElem_mem _
    exact List.mem_map.mpr ⟨reads (c.rowIndex,j),lit,rfl⟩

theorem collapsed_width {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    (three : ∀ s ∈ f,s.length = 3) : ∀ r ∈ collapsed g cap f,r.length ≤ 3 := by
  intro r seen
  rcases collapsed_row_source fits three seen with rfl | ⟨s,hs,unique,sub⟩
  · simp
  · exact (unique.length_le_of_subset sub).trans (by simp [three s hs])

theorem collapsed_source_names {g : Gadget} {cap : Nat} {f : CNF Nat} (fits : g.formula.numVars ≤ cap)
    (three : ∀ s ∈ f,s.length = 3) {v : Nat} (live : v ∈ (collapsed g cap f).vars) :
    ∃ w ∈ f.vars, v = original w := by
  obtain ⟨r,seen,b,hit⟩ := CNF.mem_vars.mp live
  rcases collapsed_row_source fits three seen with rfl | ⟨s,onSource,_,sub⟩
  · simp at hit
  · obtain ⟨l,sourceLit,eq⟩ := List.mem_map.mp (sub hit)
    exact ⟨l.1,CNF.mem_vars.mpr ⟨s,onSource,l.2,sourceLit⟩,(congrArg Prod.fst eq).symm⟩

theorem collapsed_exact (g : Gadget) (cap : Nat) {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) :
    (collapsed g cap f).Satisfiable ↔ f.Satisfiable :=
  (TwoTerminal.SignedIncidence.PositiveWitness.project_sat _).trans (prepared_sat g cap three)

attribute [local irreducible] TwoTerminal.SignedIncidence.PositiveWitness.project in
theorem collapsed_poly (g : Gadget) (cap : Nat) : ComputableInPolyTime (collapsed g cap) encCNF encCNF :=
  (TwoTerminal.SignedIncidence.PositiveWitness.project_poly.comp (prepared_poly g cap)).of_enc_eq
    (fun f => by rw [collapsed]; rfl)

def projectedSource (g : Gadget) (f : CNF Nat) : CNF Nat :=
  collapsed g g.formula.numVars (Barrier.source f)

theorem projected_source_width (g : Gadget) (f : CNF Nat) :
    ∀ r ∈ projectedSource g f,r.length ≤ 3 :=
  collapsed_width le_rfl (fun r used => ((Barrier.source_shape f).1 r used).1)

theorem projected_source_exact (g : Gadget) (f : CNF Nat) :
    (projectedSource g f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (collapsed_exact g _ (fun r used => ((Barrier.source_shape f).1 r used).1)).trans (Barrier.source_exact f)

attribute [local irreducible] collapsed Barrier.source in
theorem projected_source_poly (g : Gadget) : ComputableInPolyTime (projectedSource g) encCNF encCNF :=
  ((collapsed_poly g g.formula.numVars).comp Barrier.source_poly).of_enc_eq
    (fun f => by rw [projectedSource]; rfl)

theorem P_eq_NP_of_projected_source_solver (g : Gadget) (ask : CNF Nat → Bool)
    (runtime : ComputableInPolyTime ask encCNF encBool)
    (exact : ∀ f, ask (projectedSource g f) = true ↔ (projectedSource g f).Satisfiable)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨ask ∘ projectedSource g,runtime.comp (projected_source_poly g),fun f => ?_⟩
    exact ((exact f).trans (projected_source_exact g f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness
