import ResidualWideRelativeColourPivotScaffold

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent adjacent_symm)
open Entry.Exterior (Batch Ready)
open SharedPivot (phase)
open AffineAbsorption (State)
open PhaseJoin.Cofactor
open TwoTerminal (mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions componentQuery region_cover)

set_option maxHeartbeats 1500000

abbrev VertexWalk (g : Graph) := Relation.ReflTransGen (fun a b => adjacent g a b = true)

def VertexConnected (g : Graph) : Prop := ∀ u ∈ g.1,∀ v ∈ g.1,VertexWalk g u v

structure PivotTwin (g : Graph) (x : Nat) where
  vertex : Nat
  live : vertex ∈ g.1
  distinct : vertex ≠ x
  neighbours : ∀ v,adjacent g vertex v = adjacent g x v

private theorem together_has_var {f : CNF Nat} {m n : Nat} (h : Together f m n) : m ∈ f.vars := by
  obtain ⟨r,hr,⟨b,hl⟩,_⟩ := h
  exact CNF.mem_vars.mpr ⟨r,hr,b,hl⟩

theorem vertex_walk_of_region {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {old : Names}
    (shape : ColourScaffold code g f) (part : old ∈ regions f) {u v : Nat} {c d : Color}
    (root : code (key u c) ∈ old) (target : code (key v d) ∈ old) : VertexWalk g u v := by
  have live := Blocks.block_scope (Incidence.discover_mem.mp part) root
  have start : Incidence.atSeed (componentQuery f) (code (key u c)) ∈ regions f :=
    Incidence.discover_mem.mpr (Incidence.seed_catalogued live)
  have same := Blocks.overlap_equal (Incidence.catalogue_ready _) (Incidence.discover_mem.mp part)
    (Incidence.discover_mem.mp start) root (Incidence.seed_hit live)
  have path := Incidence.block_walk live same.symm target
  have lift {n : Nat} (walk : Relation.ReflTransGen (Incidence.hop (componentQuery f)) (code (key u c)) n) :
      ∃ w,∃ c : Color,n = code (key w c) ∧ VertexWalk g u w := by
    induction walk with
    | refl => exact ⟨u,c,rfl,.refl⟩
    | @tail y z _ link ih =>
      obtain ⟨w,c,rfl,prior⟩ := ih
      obtain ⟨next,_,d,rfl⟩ := shape.names z (Blocks.mem_active.mp link.1).1
      rcases shape.step link.2 with eq | edge
      · exact ⟨next,d,rfl,eq ▸ prior⟩
      · exact ⟨next,d,rfl,prior.tail edge⟩
  obtain ⟨w,_,eq,walk⟩ := lift path
  exact (key_eq.mp (code.injective eq)).1.symm ▸ walk

theorem vertex_connected_of_one_region {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {old : Names}
    (shape : ColourScaffold code g f) (one : regions f = [old]) : VertexConnected g := by
  intro u hu v hv
  have within (w : Nat) (hw : w ∈ g.1) : code (key w 0) ∈ old := by
    obtain ⟨part,used,inside⟩ := region_cover (together_has_var (shape.within w hw 0 0))
    exact List.mem_singleton.mp (one ▸ used) ▸ inside
  exact vertex_walk_of_region shape (one.symm ▸ List.mem_cons_self) (within u hu) (within v hv)

private theorem neighbours_scoped {g : Graph} (good : Frame g) {u v : Nat} (h : adjacent g u v = true) :
    u ∈ g.1 ∧ v ∈ g.1 ∧ u ≠ v := by
  rcases (adjacent_iff ..).mp h with a | b
  · exact ⟨(good.edges_scoped _ a).1,(good.edges_scoped _ a).2,good.loopless _ a⟩
  · exact ⟨(good.edges_scoped _ b).2,(good.edges_scoped _ b).1,Ne.symm (good.loopless _ b)⟩

private theorem spare_neighbour (code : Nat ↪ Nat) {g : Graph} (good : Frame g) {x : Nat} (hx : x ∈ g.1)
    (c : Color) {held : Names} (small : held.length ≤ 2) :
    ∃ y ∈ g.1,y ≠ x ∧ adjacent g x y = true ∧ code (key y c) ∉ held := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,xu,xv,xw⟩ := good.neighbors x hx
  by_contra no
  have h (y : Nat) (hy : y ∈ g.1) (link : adjacent g x y = true) : code (key y c) ∈ held := by
    by_contra miss
    exact no ⟨y,hy,Ne.symm (neighbours_scoped good link).2.2,link,miss⟩
  have distinct : ([u,v,w] : List Nat).Nodup := by simp [uv,uw,vw]
  have injective : Function.Injective (fun y => code (key y c)) := fun _ _ eq => (key_eq.mp (code.injective eq)).1
  have count := (distinct.map injective).length_le_of_subset (l₂ := held) (fun n used => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp used
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hy : y = u ∨ y = v ∨ y = w)
      with rfl | rfl | rfl
    · exact h _ hu xu
    · exact h _ hv xv
    · exact h _ hw xw)
  simp only [List.length_map,List.length_cons,List.length_nil] at count
  omega

theorem cut_membership {f : CNF Nat} {held ns : Names} (used : ns ∈ SharedCutLayout.areas f held)
    {n : Nat} (hn : n ∈ ns) : n ∈ f.vars ∧ n ∉ held := by
  have live := (Blocks.mem_active.mp (Blocks.block_scope (Incidence.discover_mem.mp used) hn))
  have scope : n ∈ f.distinctVars ∧ n ∉ held := by simpa [SharedCutLayout.query] using live.2
  exact ⟨CNF.mem_distinctVars.mp live.1,scope.2⟩

theorem cut_seed_name {f : CNF Nat} {held ns : Names} (used : ns ∈ SharedCutLayout.areas f held) :
    ∃ n,n ∈ ns := by
  obtain ⟨n,live,rfl⟩ := Blocks.block_cases (Incidence.discover_mem.mp used)
  exact ⟨n,Incidence.seed_hit live⟩

private theorem follow_cut {f : CNF Nat} {held ns : Names} (used : ns ∈ SharedCutLayout.areas f held)
    {m n : Nat} (hm : m ∈ ns) (pair : Together f m n) (off : n ∉ held) : n ∈ ns := by
  obtain ⟨r,hr,⟨a,ha⟩,⟨b,hb⟩⟩ := pair
  have seen := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hb⟩)
  have live : n ∈ Blocks.active (SharedCutLayout.query f held) :=
    Blocks.mem_active.mpr ⟨seen,by simpa [SharedCutLayout.query] using And.intro seen off⟩
  exact Incidence.catalogue_closed (Incidence.discover_mem.mp used) r
    (mem_local.mpr ⟨hr,(m,a),ha,hm⟩) (n,b) hb (Blocks.mem_active.mp live).2

theorem pivot_phase_cut_reaches {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    {held ns : Names} (small : held.length ≤ 2) (used : ns ∈ SharedCutLayout.areas (MixedComponents.scaffold (Repair.expose s)) held)
    {u v : Nat} {c d : Color} (hu : u ∈ g.1) (inArea : code (key u c) ∈ ns)
    (walk : VertexWalk g u v) (present : code (key v d) ≠ pivotKey code x i) (off : code (key v d) ∉ held) :
    code (key v d) ∈ ns := by
  let fill (v : Nat) := if v = x then twin.vertex else v
  have fillAway (v : Nat) : fill v ≠ x := by
    by_cases eq : v = x <;> simp [fill,eq,twin.distinct]
  have fillEdge {u v : Nat} (h : adjacent g u v = true) : adjacent g (fill u) (fill v) = true := by
    have off := (neighbours_scoped good h).2.2
    by_cases a : u = x <;> by_cases b : v = x
    · exact (off (a.trans b.symm)).elim
    · subst u
      simpa [fill,b,twin.neighbours] using h
    · subst v
      rw [show fill u = u by simp [fill,a],show fill x = twin.vertex by simp [fill],adjacent_symm,twin.neighbours,adjacent_symm]
      exact h
    · simpa [fill,a,b] using h
  let full (v : Nat) := ∀ c : Color,code (key v c) ∉ held → code (key v c) ∈ ns
  have within {v : Nat} (hv : v ∈ g.1) (away : v ≠ x) {c : Color} (start : code (key v c) ∈ ns) : full v := by
    intro d off
    exact follow_cut used start (phase_binary_within good ready reports hx hit hv away c d) off
  have notPivot {v : Nat} (off : v ≠ x) (c : Color) : code (key v c) ≠ pivotKey code x i :=
    fun eq => off (key_eq.mp (code.injective eq)).1
  have across {u v : Nat} {c : Color} (edge : adjacent g u v = true) (left : code (key u c) ≠ pivotKey code x i)
      (right : code (key v c) ≠ pivotKey code x i) (start : code (key u c) ∈ ns) (off : code (key v c) ∉ held) :
      code (key v c) ∈ ns := follow_cut used start (phase_cross_colour ready reports hit edge left right) off
  obtain ⟨_,_,_,_,rootPresent⟩ := exposed_phase_names good ready reports hit (cut_membership used inArea).1
  have sourcePresent : code (key u c) ≠ pivotKey code x i := rootPresent
  have first : ∃ w,w ≠ x ∧ full w ∧ VertexWalk g w u := by
    by_cases same : u = x
    · subst u
      obtain ⟨v,hv,apart,edge,off⟩ := spare_neighbour code good hx c small
      exact ⟨v,apart,within hv apart (across edge sourcePresent (notPivot apart c) inArea off),
        .single ((adjacent_symm g x v) ▸ edge)⟩
    · exact ⟨u,same,within hu same inArea,.refl⟩
  obtain ⟨anchor,away,all,back⟩ := first
  have progress {w : Nat} (walk : VertexWalk g anchor w) : full (fill w) := by
    induction walk with
    | refl => simpa [fill,away] using all
    | @tail a b _ edge prior =>
      obtain ⟨c,offA,offB⟩ := shared_colour_survives code (fill a) (fill b) small
      have adj := fillEdge edge
      exact within (neighbours_scoped good adj).2.1 (fillAway b)
        (across adj (notPivot (fillAway a) c) (notPivot (fillAway b) c) (prior c offA) offB)
  by_cases same : v = x
  · subst v
    obtain ⟨w,_,apart,edge,other⟩ := spare_neighbour code good hx d small
    have found : full w := by simpa [fill,apart] using progress ((back.trans walk).tail edge)
    exact across ((adjacent_symm g x w) ▸ edge) (notPivot apart d) present (found d other) off
  · have found : full v := by simpa [fill,same] using progress (back.trans walk)
    exact found d off

theorem pivot_phase_cut_fills {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (connected : VertexConnected g) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    {held ns : Names} (small : held.length ≤ 2) (used : ns ∈ SharedCutLayout.areas (MixedComponents.scaffold (Repair.expose s)) held) :
    ∀ n ∈ (MixedComponents.scaffold (Repair.expose s)).vars,n ∉ held → n ∈ ns := by
  obtain ⟨seed,inArea⟩ := cut_seed_name used
  obtain ⟨u,hu,c,rfl,_⟩ := exposed_phase_names good ready reports hit (cut_membership used inArea).1
  intro n live off
  obtain ⟨v,hv,d,rfl,present⟩ := exposed_phase_names good ready reports hit live
  exact pivot_phase_cut_reaches good ready reports hx twin hit small used hu inArea (connected u hu v hv) present off

theorem pivot_phase_one_cut_region {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (connected : VertexConnected g) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    {held : Names} (small : held.length ≤ 2) :
    (SharedCutLayout.areas (MixedComponents.scaffold (Repair.expose s)) held).length ≤ 1 := by
  let f := MixedComponents.scaffold (Repair.expose s)
  let areas := SharedCutLayout.areas f held
  have distinct : areas.Nodup := Incidence.discover_nodup _
  by_cases empty : areas = []
  · change areas.length ≤ 1
    simp [empty]
  · obtain ⟨anchor,ha⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨n,hn⟩ := cut_seed_name ha
    have live := cut_membership ha hn
    have subset : areas ⊆ [anchor] := by
      intro ns hs
      have also : n ∈ ns := pivot_phase_cut_fills good ready reports hx connected twin hit small hs n live.1 live.2
      exact List.mem_singleton.mpr (Blocks.overlap_equal (Incidence.catalogue_ready _)
        (Incidence.discover_mem.mp hs) (Incidence.discover_mem.mp ha) also hn)
    exact distinct.length_le_of_subset subset

theorem pivot_phase_pair_peel_bypass {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (connected : VertexConnected g) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) (k : Nat) :
    Peel.reduceForSolve k (Repair.expose s) = Repair.expose s ∧
      Entry.MixedSolver.attempt k s = MixedComponents.solveDirect k (Repair.expose s) := by
  let out := Repair.expose s
  have pick : Peel.pick k out = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro p _
    have count := pivot_phase_one_cut_region good ready reports hx connected twin hit (held := [p.1,p.2]) (by simp)
    rw [PairCut.areas_pair] at count
    have few : (Peel.sides out p).length ≤ 1 := by
      change (List.mergeSort ((BinaryTorsoPath.TwoCut.regions (Peel.cut out p)).filter _) _).length ≤ 1
      rw [List.length_mergeSort]
      exact (List.length_filter_le _ _).trans count
    have scarce : ¬ 2 ≤ (Peel.sides out p).length := by omega
    simp only [Peel.around,ite_eq_right scarce]
  have still (p : State × Bool) (same : p.1 = out) : (Peel.solveTick k p).1 = out := by
    rcases Peel.solve_tick_moves k p with fixed | moved
    · exact fixed.trans same
    · rw [moved,same,Peel.step,pick,Option.elim_none]
  have iterate (n : Nat) : (((Peel.solveTick k)^[n]) (out,false)).1 = out := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact still _ ih
  have fixed : Peel.reduceForSolve k out = out := iterate _
  exact ⟨fixed,congrArg (MixedComponents.solveDirect k) fixed⟩

theorem pivot_phase_single_scope {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (connected : VertexConnected g) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) :
    ∃ area,MixedComponents.scopes (Repair.expose s) = [area] := by
  let out := Repair.expose s
  have few := pivot_phase_one_cut_region good ready reports hx connected twin hit (held := []) (by simp)
  have limit : (MixedComponents.scopes out).length ≤ 1 := by
    simpa [MixedComponents.scopes,SharedCutLayout.areas,SharedCutLayout.query,regions,componentQuery] using few
  obtain ⟨v,hv,apart,_,_⟩ := spare_neighbour code good hx 0 (held := []) (by simp)
  have live := together_has_var (phase_binary_within good ready reports hx hit hv apart 0 0)
  obtain ⟨area,ha,_⟩ := region_cover live
  change area ∈ MixedComponents.scopes out at ha
  cases actual : MixedComponents.scopes out with
  | nil => simp [actual] at ha
  | cons first rest =>
    have restEmpty : rest = [] := List.length_eq_zero_iff.mp (by simpa [actual] using limit)
    exact ⟨first,by simp [restEmpty]⟩

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
