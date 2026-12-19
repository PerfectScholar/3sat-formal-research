import ResidualPositiveWitnessProjection

/-! Signed row counts and selected components survive injective relabeling and row permutations. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open _root_.CanonicalResidual.TwoTerminal.SignedIncidence.Components
  (atSeed catalogue catalogue_closed seed_hit seed_catalogued discover discover_mem block_walk hop)

set_option maxHeartbeats 900000

def rename (name : Nat → Nat) (l : Literal Nat) : Literal Nat := (name l.1,l.2)

def Relation (name : Nat → Nat) (f g : CNF Nat) : Prop :=
  (f.map (fun r => (r.map (rename name)).toFinset)).Perm (g.map List.toFinset)

private theorem transported_lit {name : Nat → Nat} {r q : Clause Nat}
    (same : (r.map (rename name)).toFinset = q.toFinset) {l : Literal Nat} :
    l ∈ q ↔ ∃ k ∈ r,rename name k = l := by
  rw [← List.mem_toFinset,← same,List.mem_toFinset,List.mem_map]

private theorem rename_inj {name : Nat → Nat} (inj : Function.Injective name) :
    Function.Injective (rename name) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ equal
  change (name v,b) = (name w,c) at equal
  obtain ⟨names,signs⟩ := Prod.mk.inj equal
  exact Prod.ext (inj names) signs

private theorem mapped_lit {name : Nat → Nat} (inj : Function.Injective name)
    {r q : Clause Nat} (same : (r.map (rename name)).toFinset = q.toFinset) (l : Literal Nat) :
    rename name l ∈ q ↔ l ∈ r := by
  rw [transported_lit same]
  exact ⟨fun ⟨k,hit,eq⟩ => rename_inj inj eq ▸ hit,fun hit => ⟨l,hit,rfl⟩⟩

theorem forward_row {name : Nat → Nat} {f g : CNF Nat} (layout : Relation name f g)
    {r : Clause Nat} (seen : r ∈ f) : ∃ q ∈ g,(r.map (rename name)).toFinset = q.toFinset := by
  have atRight := layout.mem_iff.mp (List.mem_map_of_mem (f := fun r => (r.map (rename name)).toFinset) seen)
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp atRight
  exact ⟨q,hq,eq.symm⟩

theorem backward_row {name : Nat → Nat} {f g : CNF Nat} (layout : Relation name f g)
    {q : Clause Nat} (seen : q ∈ g) : ∃ r ∈ f,(r.map (rename name)).toFinset = q.toFinset := by
  have atLeft := layout.mem_iff.mpr (List.mem_map_of_mem (f := List.toFinset) seen)
  exact List.mem_map.mp atLeft

theorem vars_image {name : Nat → Nat} {f g : CNF Nat} (layout : Relation name f g) {w : Nat} :
    w ∈ g.vars ↔ ∃ v ∈ f.vars,name v = w := by
  constructor
  · intro live
    obtain ⟨q,hq,b,atQ⟩ := CNF.mem_vars.mp live
    obtain ⟨r,hr,same⟩ := backward_row layout hq
    obtain ⟨l,hl,eq⟩ := (transported_lit same).mp atQ
    exact ⟨l.1,CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩,congrArg Prod.fst eq⟩
  · rintro ⟨v,live,rfl⟩
    obtain ⟨r,hr,b,atR⟩ := CNF.mem_vars.mp live
    obtain ⟨q,hq,same⟩ := forward_row layout hr
    exact CNF.mem_vars.mpr ⟨q,hq,b,(transported_lit same).mpr ⟨(v,b),atR,rfl⟩⟩

theorem count_relabel {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) (l : Literal Nat) :
    AutarkyProfile.occurrences g (rename name l) = AutarkyProfile.occurrences f l := by
  let test (r : Finset (Literal Nat)) := decide (rename name l ∈ r)
  have counts := (layout.filter test).length_eq.symm
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map] at counts
  have left : (fun q : Clause Nat => test q.toFinset) = fun q => q.contains (rename name l) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp [test]
  have right : (fun r : Clause Nat => test (r.map (rename name)).toFinset) = fun r => r.contains l := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [test,decide_eq_true_eq,List.mem_toFinset,List.contains_iff_mem]
    exact mapped_lit inj rfl l
  change (g.filter (fun q => test q.toFinset)).length =
    (f.filter (fun r => test (r.map (rename name)).toFinset)).length at counts
  rw [left,right] at counts
  exact counts

theorem targets_relabel {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) (v : Nat) : name v ∈ targets g ↔ v ∈ targets f := by
  have haveVar : name v ∈ g.distinctVars ↔ v ∈ f.distinctVars := by
    simp only [CNF.mem_distinctVars,vars_image layout]
    exact ⟨fun ⟨w,hw,eq⟩ => inj eq ▸ hw,fun used => ⟨v,used,rfl⟩⟩
  have polarity : eligible g (name v) = eligible f v := by
    unfold eligible
    rw [show (name v,false) = rename name (v,false) from rfl,
      show (name v,true) = rename name (v,true) from rfl,count_relabel inj layout,count_relabel inj layout]
  have insideEq : name v ∈ inside g ↔ v ∈ inside f := by
    simp only [inside,List.mem_filter,haveVar,polarity]
  simp only [target_exact,insideEq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,hq,positive,hit⟩
    obtain ⟨r,hr,same⟩ := backward_row layout hq
    exact ⟨r,hr,fun l hl => positive (rename name l) ((mapped_lit inj same l).mpr hl),
      (mapped_lit inj same (v,true)).mp hit⟩
  · rintro ⟨r,hr,positive,hit⟩
    obtain ⟨q,hq,same⟩ := forward_row layout hr
    refine ⟨q,hq,?_,(mapped_lit inj same (v,true)).mpr hit⟩
    intro l hl
    obtain ⟨k,hk,rfl⟩ := (transported_lit same).mp hl
    exact positive k hk

theorem targets_image {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {w : Nat} :
    w ∈ targets g ↔ ∃ v ∈ targets f,name v = w := by
  constructor
  · intro live
    obtain ⟨v,_,rfl⟩ := (vars_image layout).mp
      (CNF.mem_distinctVars.mp (List.mem_filter.mp (target_exact.mp live).1).1)
    exact ⟨v,(targets_relabel inj layout v).mp live,rfl⟩
  · rintro ⟨v,live,rfl⟩
    exact (targets_relabel inj layout v).mpr live

private abbrev selection (f : CNF Nat) : Trim.Query := (f,targets f)

private theorem active_iff {f : CNF Nat} {v : Nat} : v ∈ Blocks.active (selection f) ↔ v ∈ targets f := by
  rw [Blocks.mem_active]
  exact ⟨And.right,fun hit => ⟨(List.mem_filter.mp (target_exact.mp hit).1).1,hit⟩⟩

private theorem follow {q : Trim.Query} {part : Names} (listed : part ∈ catalogue q)
    {root v : Nat} (seed : root ∈ part) (path : _root_.Relation.ReflTransGen (hop q) root v) : v ∈ part := by
  induction path with
  | refl => exact seed
  | tail _ edge ih =>
    obtain ⟨active,r,hr,⟨a,atFrom⟩,⟨b,atTo⟩⟩ := edge
    exact catalogue_closed listed r (mem_local.mpr ⟨hr,(_,a),atFrom,ih⟩) (_,b) atTo
      (Blocks.mem_active.mp active).2

private theorem forward_step {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {x y : Nat} (edge : hop (selection f) x y) :
    hop (selection g) (name x) (name y) := by
  obtain ⟨active,r,hr,⟨a,atX⟩,⟨b,atY⟩⟩ := edge
  obtain ⟨q,hq,same⟩ := forward_row layout hr
  exact ⟨active_iff.mpr ((targets_relabel inj layout y).mpr (active_iff.mp active)),q,hq,
    ⟨a,(mapped_lit inj same (x,a)).mpr atX⟩,⟨b,(mapped_lit inj same (y,b)).mpr atY⟩⟩

private theorem backward_path {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {x z : Nat}
    (path : _root_.Relation.ReflTransGen (hop (selection g)) (name x) z) :
    ∃ y,name y = z ∧ _root_.Relation.ReflTransGen (hop (selection f)) x y := by
  induction path with
  | refl => exact ⟨x,rfl,.refl⟩
  | tail _ edge ih =>
    obtain ⟨y,rfl,walk⟩ := ih
    obtain ⟨active,q,hq,⟨a,atY⟩,⟨b,atEnd⟩⟩ := edge
    obtain ⟨w,chosen,rfl⟩ := (targets_image inj layout).mp (active_iff.mp active)
    obtain ⟨r,hr,same⟩ := backward_row layout hq
    exact ⟨w,rfl,walk.tail ⟨active_iff.mpr chosen,r,hr,
      ⟨a,(mapped_lit inj same (y,a)).mp atY⟩,⟨b,(mapped_lit inj same (w,b)).mp atEnd⟩⟩⟩

private theorem block_image {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {x : Nat} (liveX : x ∈ Blocks.active (selection f))
    (liveName : name x ∈ Blocks.active (selection g)) (w : Nat) :
    w ∈ atSeed (selection g) (name x) ↔ ∃ v ∈ atSeed (selection f) x,name v = w := by
  constructor
  · intro hit
    obtain ⟨v,eq,walk⟩ := backward_path inj layout (block_walk liveName rfl hit)
    exact ⟨v,follow (seed_catalogued liveX) (seed_hit liveX) walk,eq⟩
  · rintro ⟨v,hit,rfl⟩
    have original := block_walk liveX rfl hit
    have lifted : _root_.Relation.ReflTransGen (hop (selection g)) (name x) (name v) := by
      clear hit
      induction original with
      | refl => exact .refl
      | tail _ edge ih => exact ih.tail (forward_step inj layout edge)
    exact follow (seed_catalogued liveName) (seed_hit liveName) lifted

private theorem match_blocks {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {dest : Names} (listed : dest ∈ discover (selection g)) :
    ∃ src ∈ discover (selection f), ∀ w,w ∈ dest ↔ ∃ v ∈ src,name v = w := by
  obtain ⟨root,live,label⟩ := Blocks.block_cases (discover_mem.mp listed)
  obtain ⟨x,hx,rfl⟩ := (targets_image inj layout).mp (active_iff.mp live)
  have old := active_iff.mpr hx
  exact ⟨atSeed (selection f) x,discover_mem.mpr (seed_catalogued old),
    fun w => label ▸ block_image inj layout old live w⟩

private theorem lift_blocks {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {src : Names} (listed : src ∈ discover (selection f)) :
    ∃ dest ∈ discover (selection g), ∀ w,w ∈ dest ↔ ∃ v ∈ src,name v = w := by
  obtain ⟨root,live,label⟩ := Blocks.block_cases (discover_mem.mp listed)
  have new := active_iff.mpr ((targets_relabel inj layout root).mpr (active_iff.mp live))
  exact ⟨atSeed (selection g) (name root),discover_mem.mpr (seed_catalogued new),
    fun w => label ▸ block_image inj layout live new w⟩

private theorem local_backward {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {src dest : Names}
    (parts : ∀ w,w ∈ dest ↔ ∃ v ∈ src,name v = w)
    {q : Clause Nat} (seen : q ∈ localRows g dest) :
    ∃ r ∈ localRows f src,(r.map (rename name)).toFinset = q.toFinset := by
  obtain ⟨hq,l,atQ,inPart⟩ := mem_local.mp seen
  obtain ⟨r,hr,same⟩ := backward_row layout hq
  obtain ⟨k,hk,eq⟩ := (transported_lit same).mp atQ
  obtain ⟨v,hv,nameV⟩ := (parts l.1).mp inPart
  have equal : k.1 = v := inj ((congrArg Prod.fst eq).trans nameV.symm)
  exact ⟨r,mem_local.mpr ⟨hr,k,hk,equal.symm ▸ hv⟩,same⟩

private theorem local_forward {name : Nat → Nat} {f g : CNF Nat}
    (layout : Relation name f g) {src dest : Names}
    (parts : ∀ w,w ∈ dest ↔ ∃ v ∈ src,name v = w)
    {r : Clause Nat} (seen : r ∈ localRows f src) :
    ∃ q ∈ localRows g dest,(r.map (rename name)).toFinset = q.toFinset := by
  obtain ⟨hr,l,atR,inPart⟩ := mem_local.mp seen
  obtain ⟨q,hq,same⟩ := forward_row layout hr
  exact ⟨q,mem_local.mpr ⟨hq,rename name l,(transported_lit same).mpr ⟨l,atR,rfl⟩,
    (parts (name l.1)).mpr ⟨l.1,inPart,rfl⟩⟩,same⟩

open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched)
open _root_.CanonicalResidual.TwoTerminal.SignedIncidence.Components (scoped_block_owners)

private theorem scope_targets (f : CNF Nat) : targets f ⊆ inside f :=
  fun _ h => (target_exact.mp h).1

private theorem matching_transports {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {src dest : Names} (srcOn : src ∈ discover (selection f))
    (destOn : dest ∈ discover (selection g)) (parts : ∀ w,w ∈ dest ↔ ∃ v ∈ src,name v = w) :
    matched (board (localRows f src) src) = matched (board (localRows g dest) dest) := by
  classical
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨a,_,model⟩ := matching_lift yes (fun _ => false)
    apply matching_of_internal_model
      (b := fun w => a (Function.invFun name w))
      (scoped_block_owners (scope_targets g) (discover_mem.mp destOn))
    intro q hq
    obtain ⟨r,hr,same⟩ := local_backward inj layout parts hq
    obtain ⟨l,hl,inside,val⟩ := model r hr
    refine ⟨rename name l,(transported_lit same).mpr ⟨l,hl,rfl⟩,
      (parts _).mpr ⟨l.1,inside,rfl⟩,?_⟩
    change a (Function.invFun name (name l.1)) = l.2
    rw [Function.leftInverse_invFun inj l.1]
    exact val
  · intro yes
    obtain ⟨a,_,model⟩ := matching_lift yes (fun _ => false)
    apply matching_of_internal_model
      (b := a ∘ name) (scoped_block_owners (scope_targets f) (discover_mem.mp srcOn))
    intro r hr
    obtain ⟨q,hq,same⟩ := local_forward layout parts hr
    obtain ⟨k,hk,inside,val⟩ := model q hq
    obtain ⟨l,hl,rfl⟩ := (transported_lit same).mp hk
    obtain ⟨v,hv,eq⟩ := (parts (name l.1)).mp inside
    exact ⟨l,hl,inj eq ▸ hv,val⟩

private theorem exterior_lit {f : CNF Nat} {part : Names} {l : Literal Nat} :
    l ∈ SignedIncidence.Component.exteriorClause f part ↔
      (∃ r ∈ f,l ∈ r) ∧ l.1 ∉ part := by
  simp [SignedIncidence.Component.exteriorClause,List.mem_flatten]
  exact ⟨fun ⟨r,hr,hl,away⟩ => ⟨⟨r,hr,hl⟩,away⟩,fun ⟨⟨r,hr,hl⟩,away⟩ => ⟨r,hr,hl,away⟩⟩

private theorem exterior_transports {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {src dest : Names} (parts : ∀ w,w ∈ dest ↔ ∃ v ∈ src,name v = w) :
    ((SignedIncidence.Component.exteriorClause (localRows f src) src).map (rename name)).toFinset =
      (SignedIncidence.Component.exteriorClause (localRows g dest) dest).toFinset := by
  ext k
  apply Iff.symm
  rw [List.mem_toFinset,List.mem_toFinset,exterior_lit,List.mem_map]
  constructor
  · rintro ⟨⟨q,hq,atQ⟩,exterior⟩
    obtain ⟨r,hr,same⟩ := local_backward inj layout parts hq
    obtain ⟨l,hl,rfl⟩ := (transported_lit same).mp atQ
    exact ⟨l,exterior_lit.mpr ⟨⟨r,hr,hl⟩,fun hit => exterior ((parts _).mpr ⟨l.1,hit,rfl⟩)⟩,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨⟨r,hr,atR⟩,exterior⟩ := exterior_lit.mp hl
    obtain ⟨q,hq,same⟩ := local_forward layout parts hr
    refine ⟨⟨q,hq,(transported_lit same).mpr ⟨l,atR,rfl⟩⟩,?_⟩
    rintro h
    obtain ⟨v,hv,eq⟩ := (parts _).mp h
    exact exterior (inj eq ▸ hv)

open _root_.CanonicalResidual.TwoTerminal.SignedIncidence.Components (compileWith)

theorem projected_row_origin {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {q : Clause Nat} (seen : q ∈ project g) :
    ∃ r ∈ project f,(r.map (rename name)).toFinset = q.toFinset := by
  change q ∈ compileWith (selection g) at seen
  rcases List.mem_append.mp seen with header | component
  · obtain ⟨hq,ext⟩ := mem_outside.mp header
    obtain ⟨r,hr,same⟩ := backward_row layout hq
    refine ⟨r,List.mem_append_left _ (mem_outside.mpr ⟨hr,?_⟩),same⟩
    intro l hl picked
    exact ext (rename name l) ((mapped_lit inj same l).mpr hl)
      ((targets_relabel inj layout l.1).mpr picked)
  · obtain ⟨dest,found,inPart⟩ := List.mem_flatMap.mp component
    obtain ⟨src,old,parts⟩ := match_blocks inj layout found
    have sameMatch := matching_transports inj layout old found parts
    cases choice : matched (board (localRows g dest) dest) with
    | true => simp [SignedIncidence.Component.project,choice] at inPart
    | false =>
      have before := sameMatch.trans choice
      have eq := List.mem_singleton.mp
        (by simpa [SignedIncidence.Component.project,choice] using inPart :
          q ∈ [SignedIncidence.Component.exteriorClause (localRows g dest) dest])
      subst q
      refine ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨src,old,?_⟩),
        exterior_transports inj layout parts⟩
      simp [SignedIncidence.Component.project,before]

theorem projected_row_image {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) {r : Clause Nat} (seen : r ∈ project f) :
    ∃ q ∈ project g,(r.map (rename name)).toFinset = q.toFinset := by
  change r ∈ compileWith (selection f) at seen
  rcases List.mem_append.mp seen with header | component
  · obtain ⟨hr,ext⟩ := mem_outside.mp header
    obtain ⟨q,hq,same⟩ := forward_row layout hr
    refine ⟨q,List.mem_append_left _ (mem_outside.mpr ⟨hq,?_⟩),same⟩
    intro l hl picked
    obtain ⟨k,hk,rfl⟩ := (transported_lit same).mp hl
    exact ext k hk ((targets_relabel inj layout k.1).mp picked)
  · obtain ⟨src,found,inPart⟩ := List.mem_flatMap.mp component
    obtain ⟨dest,new,parts⟩ := lift_blocks inj layout found
    have sameMatch := matching_transports inj layout found new parts
    cases choice : matched (board (localRows f src) src) with
    | true => simp [SignedIncidence.Component.project,choice] at inPart
    | false =>
      have after := sameMatch.symm.trans choice
      have eq := List.mem_singleton.mp
        (by simpa [SignedIncidence.Component.project,choice] using inPart :
          r ∈ [SignedIncidence.Component.exteriorClause (localRows f src) src])
      subst r
      refine ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨dest,new,?_⟩),
        exterior_transports inj layout parts⟩
      simp [SignedIncidence.Component.project,after]

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout
