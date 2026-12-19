import ResidualPositiveWitnessActualCoverageSelection

/-! The actual covering projection contracts each surviving witness star back to one source clause. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open LinearEncoding (Indexed original)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness
  (bareLink copies_distinct core_slot)
open TwoTerminal (Names localRows mem_local mem_outside)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence (inside_eligible occurrence_unique matching_lift board)
open TwoTerminal.SignedIncidence.Components (catalogue discover discover_mem catalogue_closed
  block_walk hop seed_hit compileWith)
open TwoTerminal.SignedIncidence.PositiveWitness (target_exact project_sat project_poly)
open ClosedComponentSqueeze.Provenance (slice mem_slice)
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched)

set_option maxHeartbeats 1300000
attribute [local irreducible] residual raw encode

local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets
local notation "projectAll" => TwoTerminal.SignedIncidence.PositiveWitness.project
local notation "projectBlock" => TwoTerminal.SignedIncidence.Component.project
local notation "exterior" => TwoTerminal.SignedIncidence.Component.exteriorClause

private abbrev query (g : Gadget) (cap : Nat) (f : CNF Nat) : Trim.Query :=
  (residual g cap f,marked (residual g cap f))

section Readback

variable {g : Gadget} {cap : Nat} {f : CNF Nat} {name : Nat → Nat}
variable (valid : f.IsExactThreeDistinct) (fits : g.formula.numVars ≤ cap)
variable (inj : Function.Injective name) (shown : Presented g f (raw g f) name)
variable (readback : ∀ v ∈ (encode g f).vars,decodeName g f (name v) = v)

private theorem slot_of_presented_center {p : Indexed} {r : Clause Nat}
    (row : r.Perm (slice (residual g cap f) ((core p).relabel name))) {l : Literal Nat} (hit : l ∈ r) :
    ∃ j < 3,l = (name (copy (p,j)),true) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (mem_slice.mp (row.mem_iff.mp hit)).1
  obtain ⟨j,hj,rfl⟩ := core_slot ha
  exact ⟨j,hj,rfl⟩

include valid fits inj shown readback in
private theorem only_relay_marker {s : Site} {r : Clause Nat}
    (row : r.Perm ((bareLink s).relabel name)) {l : Literal Nat} (used : l ∈ r)
    (selected : l.1 ∈ marked (residual g cap f)) : l = (name (copy s),false) := by
  have listed : l ∈ [(name (copy s),false),(name (original (reads s).1),(reads s).2)] := row.mem_iff.mp used
  rcases List.mem_cons.mp listed with yes | other
  · exact yes
  · have eq : l.1 = name (original (reads s).1) := congrArg Prod.fst (List.mem_singleton.mp other)
    exact ((source_name_unselected valid fits inj shown readback _) (eq ▸ selected)).elim

include valid fits inj shown readback in
private theorem shares_center {center r : Clause Nat} (hc : center ∈ residual g cap f)
    (hr : r ∈ residual g cap f) {v w : Nat} (start : (v,true) ∈ center)
    (vHidden : v ∈ marked (residual g cap f)) (wHidden : w ∈ marked (residual g cap f))
    {a b : Bool} (first : (v,a) ∈ r) (second : (w,b) ∈ r) : (w,true) ∈ center := by
  rcases residual_row_from_source valid fits inj shown hr with rfl | ⟨_,_,row⟩ | ⟨_,_,row⟩
  · exact (List.not_mem_nil first).elim
  · obtain ⟨_,_,va⟩ := slot_of_presented_center row first
    obtain ⟨_,_,wb⟩ := slot_of_presented_center row second
    have aTrue : a = true := congrArg Prod.snd va
    have bTrue : b = true := congrArg Prod.snd wb
    have same := occurrence_unique (inside_eligible (target_exact.mp vHidden).1 true) hr hc (aTrue ▸ first) start
    exact same ▸ (bTrue ▸ second)
  · have firstName := only_relay_marker valid fits inj shown readback row first vHidden
    have secondName := only_relay_marker valid fits inj shown readback row second wHidden
    have names : v = w := (congrArg Prod.fst firstName).trans (congrArg Prod.fst secondName).symm
    exact names ▸ start

structure Center (g : Gadget) (cap : Nat) (f : CNF Nat) (name : Nat → Nat) (part : Names) where
  idx : Indexed
  source : idx ∈ f.zipIdx
  row : Clause Nat
  member : row ∈ residual g cap f
  slots : ∀ l ∈ row,∃ j < 3,l = (name (copy (idx,j)),true)
  exactNames : ∀ v,v ∈ part ↔ (v,true) ∈ row

private theorem chosen_of_part {part : Names} (found : part ∈ discover (query g cap f)) {v : Nat}
    (inside : v ∈ part) : v ∈ marked (residual g cap f) :=
  (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp found) inside)).2

include valid fits inj shown readback in
theorem block_has_center {part : Names} (found : part ∈ discover (query g cap f)) :
    Nonempty (Center g cap f name part) := by
  have chart : part ∈ catalogue (query g cap f) := discover_mem.mp found
  obtain ⟨root,active,label⟩ := Blocks.block_cases chart
  have rootIn : root ∈ part := label ▸ seed_hit active
  obtain ⟨s,hs,equal,alive⟩ :=
    (selected_are_live_copies valid fits inj shown readback).mp (Blocks.mem_active.mp active).2
  obtain ⟨r,hr,hit⟩ := residual_both g cap f _ alive true
  have form := positive_marker_in_center valid fits inj shown hs hr (equal ▸ hit)
  have slots (l : Literal Nat) (used : l ∈ r) : ∃ j < 3,l = (name (copy (s.1,j)),true) :=
    slot_of_presented_center form used
  have site := (site_mem.mp hs).1
  have selected {v : Nat} (used : (v,true) ∈ r) : v ∈ marked (residual g cap f) := by
    obtain ⟨j,hj,same⟩ := slots _ used
    exact (selected_are_live_copies valid fits inj shown readback).mpr
      ⟨(s.1,j),site_mem.mpr ⟨site,hj⟩,congrArg Prod.fst same,CNF.mem_vars.mpr ⟨r,hr,true,used⟩⟩
  have localRoot : r ∈ localRows (residual g cap f) part := mem_local.mpr ⟨hr,(root,true),hit,rootIn⟩
  have connected {v : Nat} (chain : Relation.ReflTransGen (hop (query g cap f)) root v) : (v,true) ∈ r := by
    induction chain with
    | refl => exact hit
    | tail _ edge previous =>
      obtain ⟨live,q,hq,⟨a,first⟩,⟨b,second⟩⟩ := edge
      exact shares_center valid fits inj shown readback hr hq previous (selected previous)
        (Blocks.mem_active.mp live).2 first second
  exact ⟨⟨s.1,site,r,hr,slots,fun v =>
    ⟨fun h => connected (block_walk active label h),
      fun h => catalogue_closed chart r localRoot (v,true) h (selected h)⟩⟩⟩

include valid fits inj shown in
private theorem local_relay_of_slot {part : Names} (c : Center g cap f name part) {j : Nat} (hj : j < 3)
    (onCenter : (name (copy (c.idx,j)),true) ∈ c.row) :
    ∃ r ∈ localRows (residual g cap f) part,r.Perm ((bareLink (c.idx,j)).relabel name) := by
  let v := name (copy (c.idx,j))
  have alive : v ∈ (residual g cap f).vars := CNF.mem_vars.mpr ⟨c.row,c.member,true,onCenter⟩
  obtain ⟨r,hr,hit⟩ := residual_both g cap f _ alive false
  exact ⟨r,mem_local.mpr ⟨hr,(v,false),hit,(c.exactNames v).mpr onCenter⟩,
    negative_marker_in_relay valid fits inj shown (site_mem.mpr ⟨c.source,hj⟩) hr hit⟩

include valid fits inj shown readback in
theorem block_projects_exact {part : Names} (found : part ∈ discover (query g cap f))
    (c : Center g cap f name part) :
    ∃ out : Clause Nat,projectBlock (localRows (residual g cap f) part) part = [out] ∧ out.Nodup ∧
      ∀ l,l ∈ out ↔ ∃ j < 3,(name (copy (c.idx,j)),true) ∈ c.row ∧
        l = (name (original (reads (c.idx,j)).1),(reads (c.idx,j)).2) := by
  let F := residual g cap f
  let out := exterior (localRows F part) part
  have noMatch : matched (board (localRows F part) part) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨root,active,label⟩ := Blocks.block_cases (discover_mem.mp found)
    have inPart : root ∈ part := label ▸ seed_hit active
    obtain ⟨a,_,model⟩ := matching_lift yes (fun _ => false)
    obtain ⟨l,hl,_,truth⟩ := model c.row
      (mem_local.mpr ⟨c.member,(root,true),(c.exactNames root).mp inPart,inPart⟩)
    obtain ⟨j,hj,rfl⟩ := c.slots l hl
    obtain ⟨r,hr,reordered⟩ := local_relay_of_slot valid fits inj shown c hj hl
    obtain ⟨k,hk,inside,contrary⟩ := model r hr
    rw [only_relay_marker valid fits inj shown readback reordered hk (chosen_of_part found inside)] at contrary
    exact Bool.false_ne_true (contrary.symm.trans truth)
  have oneRow : projectBlock (localRows F part) part = [out] := by
    rw [TwoTerminal.SignedIncidence.Component.project,ite_eq_right (by simp [noMatch])]
  refine ⟨out,oneRow,List.nodup_dedup _,?_⟩
  intro l
  suffices forwards : l ∈ out → ∃ j < 3,(name (copy (c.idx,j)),true) ∈ c.row ∧
      l = (name (original (reads (c.idx,j)).1),(reads (c.idx,j)).2) by
    refine ⟨forwards,?_⟩
    rintro ⟨j,hj,headOn,rfl⟩
    let s : Site := (c.idx,j)
    obtain ⟨linkRow,foundRow,perm⟩ := local_relay_of_slot valid fits inj shown c hj headOn
    have exteriorRead : (name (original (reads s).1),(reads s).2) ∈ linkRow :=
      perm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have outside : name (original (reads s).1) ∉ part := fun hit =>
      source_name_unselected valid fits inj shown readback _ (chosen_of_part found hit)
    exact List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨List.mem_flatten.mpr ⟨linkRow,foundRow,exteriorRead⟩,by simpa using outside⟩)
  intro hl
  have ⟨inRows,off⟩ := List.mem_filter.mp (List.mem_dedup.mp hl)
  have outOfPart : l.1 ∉ part := by
    intro contains
    rw [List.contains_iff_mem.mpr contains] at off
    exact Bool.false_ne_true off
  obtain ⟨r,hr,onRow⟩ := List.mem_flatten.mp inRows
  obtain ⟨used,k,hit,inPart⟩ := mem_local.mp hr
  have selected := chosen_of_part found inPart
  rcases residual_row_from_source valid fits inj shown used with rfl | ⟨_,_,center⟩ | ⟨t,ht,relay⟩
  · exact (List.not_mem_nil onRow).elim
  · obtain ⟨_,_,sign⟩ := slot_of_presented_center center hit
    have positive : (k.1,true) ∈ r := by
      have b : k.2 = true := congrArg Prod.snd sign
      rw [← b,Prod.eta]
      exact hit
    have same := occurrence_unique (inside_eligible (target_exact.mp selected).1 true) used c.member
      positive ((c.exactNames _).mp inPart)
    have hitHead := same ▸ onRow
    obtain ⟨_,_,whereLit⟩ := c.slots l hitHead
    have yes : (l.1,true) ∈ c.row := by
      have b : l.2 = true := congrArg Prod.snd whereLit
      rw [← b,Prod.eta]
      exact hitHead
    exact (outOfPart ((c.exactNames _).mpr yes)).elim
  · have marker := only_relay_marker valid fits inj shown readback relay hit selected
    have tName : k.1 = name (copy t) := congrArg Prod.fst marker
    have tIn : name (copy t) ∈ part := tName ▸ inPart
    have tOn := (c.exactNames _).mp tIn
    obtain ⟨j,hj,same⟩ := c.slots _ tOn
    have asSite := copies_distinct ht (site_mem.mpr ⟨c.source,hj⟩) (inj (congrArg Prod.fst same))
    have listed : l ∈ [(name (copy t),false),(name (original (reads t).1),(reads t).2)] := relay.mem_iff.mp onRow
    rcases List.mem_cons.mp listed with first | second
    · have sameName : l.1 = name (copy t) := congrArg Prod.fst first
      exact (outOfPart (sameName.symm ▸ tIn)).elim
    · exact ⟨j,hj,asSite ▸ tOn,asSite ▸ List.mem_singleton.mp second⟩

include valid fits inj shown readback in
theorem block_projects_source {part : Names} (found : part ∈ discover (query g cap f))
    (c : Center g cap f name part) :
    ∃ out : Clause Nat,projectBlock (localRows (residual g cap f) part) part = [out] ∧ out.Nodup ∧
      ∀ l ∈ out,∃ j < 3,(name (copy (c.idx,j)),true) ∈ c.row ∧
        l = (name (original (reads (c.idx,j)).1),(reads (c.idx,j)).2) := by
  obtain ⟨out,one,unique,relation⟩ := block_projects_exact valid fits inj shown readback found c
  exact ⟨out,one,unique,fun l used => (relation l).mp used⟩

include valid inj in
private theorem slots_read_distinct {p : Indexed} (fromSource : p ∈ f.zipIdx) {j k : Nat}
    (hj : j < 3) (hk : k < 3) (h : name (original (reads (p,j)).1) = name (original (reads (p,k)).1)) :
    j = k := by
  have src := valid _ (List.fst_mem_of_mem_zipIdx fromSource)
  have a : j < p.1.length := src.1 ▸ hj
  have b : k < p.1.length := src.1 ▸ hk
  have a' : j < (p.1.map Prod.fst).length := by simpa using a
  have b' : k < (p.1.map Prod.fst).length := by simpa using b
  have same := inj h
  unfold original at same
  have chosen : (reads (p,j)).1 = (reads (p,k)).1 := by omega
  apply (src.2.getElem_inj_iff (hi := a') (hj := b')).mp
  simpa only [List.getElem_map,← reads_get a,← reads_get b] using chosen

include valid fits inj shown readback in
theorem block_output_length {part : Names} (found : part ∈ discover (query g cap f))
    (c : Center g cap f name part) {out : Clause Nat}
    (printed : projectBlock (localRows (residual g cap f) part) part = [out]) : out.length = c.row.length := by
  classical
  obtain ⟨q,one,unique,relation⟩ := block_projects_exact valid fits inj shown readback found c
  have same : q = out := List.cons.inj (one.symm.trans printed) |>.1
  subst q
  let marker (j : Nat) : Literal Nat := (name (copy (c.idx,j)),true)
  let value (j : Nat) : Literal Nat := (name (original (reads (c.idx,j)).1),(reads (c.idx,j)).2)
  let occupied : Finset Nat := (Finset.range 3).filter (fun j => marker j ∈ c.row)
  have inUse {j : Nat} : j ∈ occupied ↔ j < 3 ∧ marker j ∈ c.row := by simp [occupied]
  have sourceImage : c.row.toFinset = occupied.image marker := by
    ext l
    rw [List.mem_toFinset,Finset.mem_image]
    constructor
    · intro seen
      obtain ⟨j,hj,eq⟩ := c.slots l seen
      have markedHere : marker j ∈ c.row := by
        change (name (copy (c.idx,j)),true) ∈ c.row
        exact eq ▸ seen
      exact ⟨j,inUse.mpr ⟨hj,markedHere⟩,eq.symm⟩
    · rintro ⟨j,active,rfl⟩
      exact (inUse.mp active).2
  have outputImage : out.toFinset = occupied.image value := by
    ext l
    rw [List.mem_toFinset,Finset.mem_image,relation]
    exact ⟨fun ⟨j,hj,seen,eq⟩ => ⟨j,inUse.mpr ⟨hj,seen⟩,eq.symm⟩,
      fun ⟨j,seen,eq⟩ => ⟨j,(inUse.mp seen).1,(inUse.mp seen).2,eq.symm⟩⟩
  have markerInj : Set.InjOn marker ↑occupied := by
    intro j _ k _ eq
    have collision : copy (c.idx,j) = copy (c.idx,k) := inj (congrArg Prod.fst eq)
    change 4*(3*c.idx.2+j)+1 = 4*(3*c.idx.2+k)+1 at collision
    omega
  have valueInj : Set.InjOn value ↑occupied := by
    intro j hj k hk eq
    exact slots_read_distinct valid inj c.source (inUse.mp hj).1 (inUse.mp hk).1 (congrArg Prod.fst eq)
  rw [← List.toFinset_card_of_nodup unique,← List.toFinset_card_of_nodup (residual_row_nodup valid c.member),
    outputImage,sourceImage,Finset.card_image_of_injOn valueInj,Finset.card_image_of_injOn markerInj]

include valid fits inj shown readback in
theorem nonempty_touches_marked {r : Clause Nat} (used : r ∈ residual g cap f) (alive : r ≠ []) :
    ∃ l ∈ r,l.1 ∈ marked (residual g cap f) := by
  rcases residual_row_from_source valid fits inj shown used with rfl | ⟨p,hp,center⟩ | ⟨s,hs,relay⟩
  · exact (alive rfl).elim
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r alive
    obtain ⟨j,hj,same⟩ := slot_of_presented_center center hl
    exact ⟨l,hl,(selected_are_live_copies valid fits inj shown readback).mpr
      ⟨(p,j),site_mem.mpr ⟨hp,hj⟩,congrArg Prod.fst same,CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩⟩⟩
  · have marker : (name (copy s),false) ∈ r := relay.mem_iff.mpr List.mem_cons_self
    exact ⟨(name (copy s),false),marker,(selected_are_live_copies valid fits inj shown readback).mpr
      ⟨s,hs,rfl,CNF.mem_vars.mpr ⟨r,used,false,marker⟩⟩⟩

include valid fits inj shown readback in
private theorem header_is_empty {r : Clause Nat} (found : r ∈ Trim.header (query g cap f)) : r = [] := by
  by_contra alive
  obtain ⟨used,allExterior⟩ := mem_outside.mp found
  obtain ⟨l,hl,hidden⟩ := nonempty_touches_marked valid fits inj shown readback used alive
  exact allExterior l hl hidden

include valid fits inj shown readback in
theorem projected_row_has_no_unit {r : Clause Nat} (used : r ∈ projectAll (residual g cap f)) : r.length ≠ 1 := by
  change r ∈ compileWith (query g cap f) at used
  rcases List.mem_append.mp used with header | block
  · simp [header_is_empty valid fits inj shown readback header]
  · obtain ⟨part,found,localOut⟩ := List.mem_flatMap.mp block
    obtain ⟨c⟩ := block_has_center valid fits inj shown readback found
    obtain ⟨out,same,_,_⟩ := block_projects_source valid fits inj shown readback found c
    rw [same] at localOut
    obtain rfl := List.mem_singleton.mp localOut
    rw [block_output_length valid fits inj shown readback found c same]
    exact residual_no_unit c.member

include valid fits inj shown readback in
theorem projected_row_source {r : Clause Nat} (used : r ∈ projectAll (residual g cap f)) :
    r = [] ∨ ∃ source ∈ f,r.Nodup ∧ r ⊆ source.relabel (name ∘ original) := by
  change r ∈ compileWith (query g cap f) at used
  rcases List.mem_append.mp used with header | block
  · exact .inl (header_is_empty valid fits inj shown readback header)
  · obtain ⟨part,found,localOut⟩ := List.mem_flatMap.mp block
    obtain ⟨c⟩ := block_has_center valid fits inj shown readback found
    obtain ⟨out,same,unique,bySlot⟩ := block_projects_source valid fits inj shown readback found c
    rw [same] at localOut
    obtain rfl := List.mem_singleton.mp localOut
    have source := List.fst_mem_of_mem_zipIdx c.source
    refine .inr ⟨c.idx.1,source,unique,fun l hl => ?_⟩
    obtain ⟨j,hj,_,rfl⟩ := bySlot l hl
    have slot : j < c.idx.1.length := (valid _ source).1.symm ▸ hj
    have lit : reads (c.idx,j) ∈ c.idx.1 := by rw [reads_get slot]; exact List.getElem_mem _
    exact List.mem_map.mpr ⟨reads (c.idx,j),lit,rfl⟩

theorem projected_literal_origin {r : Clause Nat} (hr : r ∈ projectAll (residual g cap f))
    {l : Literal Nat} (hit : l ∈ r) : ∃ q ∈ residual g cap f,l ∈ q := by
  change r ∈ compileWith (query g cap f) at hr
  rcases List.mem_append.mp hr with header | blocks
  · exact ⟨r,(mem_outside.mp header).1,hit⟩
  · obtain ⟨part,_,localOut⟩ := List.mem_flatMap.mp blocks
    unfold TwoTerminal.SignedIncidence.Component.project at localOut
    split at localOut
    · exact (List.not_mem_nil localOut).elim
    · obtain rfl := List.mem_singleton.mp localOut
      obtain ⟨q,hq,hl⟩ := List.mem_flatten.mp (List.mem_filter.mp (List.mem_dedup.mp hit)).1
      exact ⟨q,(mem_local.mp hq).1,hl⟩

include valid fits inj shown readback in
theorem exterior_source_literal_survives {w : Nat} {bit : Bool} {r : Clause Nat}
    (used : r ∈ residual g cap f) (hit : (name (original w),bit) ∈ r) :
    ∃ q ∈ projectAll (residual g cap f),(name (original w),bit) ∈ q := by
  let F := residual g cap f
  have unselected := source_name_unselected valid fits inj shown readback w
  rcases residual_row_from_source valid fits inj shown used with rfl | ⟨p,hp,center⟩ | ⟨s,hs,relay⟩
  · exact (List.not_mem_nil hit).elim
  · obtain ⟨j,hj,eq⟩ := slot_of_presented_center center hit
    have alive : name (original w) ∈ F.vars := CNF.mem_vars.mpr ⟨r,used,bit,hit⟩
    exact (unselected ((selected_are_live_copies valid fits inj shown readback).mpr
      ⟨(p,j),site_mem.mpr ⟨hp,hj⟩,congrArg Prod.fst eq,alive⟩)).elim
  · have marker : (name (copy s),false) ∈ r := relay.mem_iff.mpr List.mem_cons_self
    have alive : name (copy s) ∈ F.vars := CNF.mem_vars.mpr ⟨r,used,false,marker⟩
    have selected := (selected_are_live_copies valid fits inj shown readback).mpr ⟨s,hs,rfl,alive⟩
    have lit : (name (original w),bit) ∈
        [(name (copy s),false),(name (original (reads s).1),(reads s).2)] := relay.mem_iff.mp hit
    have asRead : (name (original w),bit) = (name (original (reads s).1),(reads s).2) := by
      rcases List.mem_cons.mp lit with inSite | externalTail
      · have sameName : name (original w) = name (copy s) := congrArg Prod.fst inSite
        exact (unselected (sameName.symm ▸ selected)).elim
      · exact List.mem_singleton.mp externalTail
    have active : name (copy s) ∈ Blocks.active (query g cap f) :=
      Blocks.mem_active.mpr ⟨CNF.mem_distinctVars.mpr alive,selected⟩
    obtain ⟨part,atCatalogue,inPart⟩ := Blocks.block_cover
      (k := ProjectionWidth.RelativeBorder.Search.fuel (query g cap f)) active
    have found : part ∈ discover (query g cap f) := discover_mem.mpr atCatalogue
    obtain ⟨c⟩ := block_has_center valid fits inj shown readback found
    have onCenter := (c.exactNames _).mp inPart
    obtain ⟨j,hj,eq⟩ := c.slots _ onCenter
    have asSlot := copies_distinct hs (site_mem.mpr ⟨c.source,hj⟩) (inj (congrArg Prod.fst eq))
    obtain ⟨out,same,_,decoded⟩ := block_projects_exact valid fits inj shown readback found c
    have printed : out ∈ projectAll F := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨part,found,same.symm ▸ List.mem_singleton_self out⟩)
    exact ⟨out,printed,(decoded _).mpr ⟨j,hj,asSlot ▸ onCenter,asSlot ▸ asRead⟩⟩

include valid fits inj shown readback in
theorem projection_has_both_signs : PureSweep.BothSigns (projectAll (residual g cap f)) := by
  intro v used sign
  obtain ⟨r,hr,bit,hit⟩ := CNF.mem_vars.mp used
  rcases projected_row_source valid fits inj shown readback hr with rfl | ⟨s,hs,_,incl⟩
  · exact (List.not_mem_nil hit).elim
  · obtain ⟨l,_,eq⟩ := List.mem_map.mp (incl hit)
    have named : v = name (original l.1) := (congrArg Prod.fst eq).symm
    subst v
    obtain ⟨q,hq,hp⟩ := projected_literal_origin hr hit
    have alive : name (original l.1) ∈ (residual g cap f).vars := CNF.mem_vars.mpr ⟨q,hq,bit,hp⟩
    obtain ⟨z,hz,hLit⟩ := residual_both g cap f _ alive sign
    exact exterior_source_literal_survives valid fits inj shown readback hz hLit

end Readback

def projectedHardResidual (g : Gadget) (f : CNF Nat) : CNF Nat := projectAll (hardResidual g f)

theorem projected_hard_width (g : Gadget) (f : CNF Nat) : ∀ r ∈ projectedHardResidual g f,r.length ≤ 3 := by
  let src := Barrier.source f
  have valid := (Barrier.source_shape f).1
  obtain ⟨name,inj,read,shown⟩ := raw_presented_with_readback g valid
  intro r used
  rcases projected_row_source (cap := g.formula.numVars) valid le_rfl inj shown (fun v hv => (read v hv).2)
      (show r ∈ projectAll (residual g g.formula.numVars src) from used) with rfl | ⟨s,hs,unique,sub⟩
  · decide
  · exact (unique.length_le_of_subset sub).trans (by simp [(valid s hs).1])

theorem projected_hard_no_unit (g : Gadget) (f : CNF Nat) : ∀ r ∈ projectedHardResidual g f,r.length ≠ 1 := by
  have valid := (Barrier.source_shape f).1
  obtain ⟨_,inj,read,shown⟩ := raw_presented_with_readback g valid
  exact fun _ used => projected_row_has_no_unit (cap := g.formula.numVars) valid le_rfl inj shown
    (fun v hv => (read v hv).2) used

theorem projected_hard_both (g : Gadget) (f : CNF Nat) : PureSweep.BothSigns (projectedHardResidual g f) := by
  have valid := (Barrier.source_shape f).1
  obtain ⟨_,inj,read,shown⟩ := raw_presented_with_readback g valid
  exact projection_has_both_signs (cap := g.formula.numVars) valid le_rfl inj shown (fun v hv => (read v hv).2)

theorem projected_hard_pure_fixed (g : Gadget) (f : CNF Nat) :
    PureSweep.prepare (projectedHardResidual g f) = projectedHardResidual g f :=
  PureSweep.prepare_of_both (projected_hard_both g f)

theorem projected_hard_exact (g : Gadget) (f : CNF Nat) :
    (projectedHardResidual g f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (project_sat _).trans (hard_residual_exact g f)

theorem projected_hard_poly (g : Gadget) : ComputableInPolyTime (projectedHardResidual g) encCNF encCNF :=
  (project_poly.comp (hard_residual_poly g)).of_enc_eq (fun _ => rfl)

theorem P_eq_NP_of_actual_projected_solver (g : Gadget) (solve : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solve encCNF encBool)
    (exact : ∀ f,solve (projectedHardResidual g f) = true ↔ (projectedHardResidual g f).Satisfiable)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have solves : EUThreeSAT ∈ P encCNF :=
    mem_P.mpr ⟨solve ∘ projectedHardResidual g,runtime.comp (projected_hard_poly g),
      fun f => ((exact f).trans (projected_hard_exact g f)).symm⟩
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P solves enc

open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

local notation "coveringRun" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.run

def hardCoveringResult (g : Gadget) (f : CNF Nat) : Option Bool :=
  coveringRun g.formula.numVars (OccurrenceComponentCount.image (Encoding.reduce g f))

theorem hard_covering_result_exact {g : Gadget} {f : CNF Nat} {b : Bool}
    (reply : hardCoveringResult g f = some b) : b = true ↔ f ∈ EUThreeSAT := by
  have first := CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.run_exact
    (show coveringRun g.formula.numVars (OccurrenceComponentCount.image (Encoding.reduce g f)) = some b from reply)
  exact first.trans ((OccurrenceComponentCount.image_exact _).trans (Encoding.reduce_exact g f))

attribute [local irreducible] OccurrenceComponentCount.image Encoding.reduce in
theorem hard_covering_result_poly (g : Gadget) :
    ComputableInPolyTime (hardCoveringResult g) encCNF (encOption encBool) := by
  have core := CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.run_poly
    g.formula.numVars
  exact (core.comp (OccurrenceComponentCount.image_poly.comp (Encoding.reduce_poly g))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] hardCoveringResult projectedHardResidual in
theorem P_eq_NP_of_actual_unresolved_projection_solver (g : Gadget) (ask : CNF Nat → Bool)
    (runtime : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f,hardCoveringResult g f = none →
      (ask (projectedHardResidual g f) = true ↔ (projectedHardResidual g f).Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let decide (f : CNF Nat) := (hardCoveringResult g f).getD (ask (projectedHardResidual g f))
  have native : ComputableInPolyTime decide encCNF encBool :=
    optionGetDWithInput (hard_covering_result_poly g) (runtime.comp (projected_hard_poly g))
  have solves : EUThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨decide,native,?_⟩
    intro f
    cases result : hardCoveringResult g f with
    | none => simpa only [decide,result,Option.getD_none] using
        ((correct f result).trans (projected_hard_exact g f)).symm
    | some b => simpa only [decide,result,Option.getD_some] using (hard_covering_result_exact result).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P solves enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
