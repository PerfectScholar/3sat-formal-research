import ResidualColourPairRigidForestDecision

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Controls

open Cslib.Logic.PL
open Erase (erase)
open Realize (node)
open TwoPortProjection.Discovery (mem_component)
open CanonicalResidual.ParityElimination.WidthTwo
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxHeartbeats 550000
set_option maxRecDepth 12000

abbrev Config := Bool × Bool

private def pairs : List Edge := [(4,5),(6,7),(8,9)]
def odd : List Edge := [(0,1),(0,2),(1,2),(0,3)] ++ pairs
private def activeEdges : List Edge := [(0,1),(0,2)] ++ pairs
private def core : Graph := (List.range 10,odd)

def wires (c : Config) : List Edge :=
  activeEdges ++ [(1,4),(2,6),(3,6),(3,8)] ++ (if c.1 then [(1,8)] else []) ++
    (if c.2 then [(2,4),(1,5),(2,5)] else [])

def graph (c : Config) : Graph := Realize.make core (wires c)
def view (c : Config) : Erase.Pattern := Realize.view core (wires c)

def frozen : List Nat := [node 1,node 2,node 3]
private def moving : List Nat := [node 4,node 5,node 6,node 7,node 8,node 9]
private def names : List Nat := node 0 :: (frozen ++ moving)

private theorem scoped_core : PairQuotient.ScopedEdges core := by
  have all : odd.all (fun e => decide (e.1 ∈ core.1 ∧ e.2 ∈ core.1)) = true := by decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

theorem ordered (c : Config) : Realize.OrderedSupport core (wires c) := by
  have all : (wires c).all (fun e => decide (e.1 ∈ core.1 ∧ e.2 ∈ core.1 ∧ e.1 < e.2)) = true := by
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

theorem odd_mem (c : Config) (e : Edge) :
    e ∈ (erase (view c)).2 ↔ e ∈ odd.map Realize.wire := Realize.view_edges scoped_core

theorem table_mem_iff (c : Config) (e : Edge) :
    e ∈ table (view c) ↔ e ∈ (wires c).map Realize.wire := Realize.view_table (ordered c)

private theorem exterior (c : Config) : (erase (view c)).1 = names := by
  have filtered :
      (graph c).1.filter (Erase.kept (view c)) = (graph c).1.filter (fun v => names.contains v) := by
    apply List.filter_congr
    intro v live
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    have get : v ∈ (erase (view c)).1 ↔ v ∈ names := Realize.view_exterior
    exact ⟨fun h => get.mp (Erase.erase_mem.mpr ⟨live,h⟩),fun h => (Erase.erase_mem.mp (get.mpr h)).2⟩
  change (graph c).1.filter (Erase.kept (view c)) = names
  rw [filtered]
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

private def shownFrame (c : Config) : CNF Nat :=
  let es := odd.map Realize.wire
  let chosen := ((wires c).map Realize.wire).filter (fun e => es.contains e || es.contains (e.2,e.1))
  es.map (row false) ++ chosen.map (row true)

private theorem binary_mem (c : Config) (r : Clause Nat) : r ∈ frame (view c) ↔ r ∈ shownFrame c := by
  simp only [frame,active,shownFrame,List.mem_append,List.mem_map,List.mem_filter,odd_mem,table_mem_iff,
    adjacent_iff,Bool.or_eq_true,List.contains_iff_mem]

def sample (a b d : Bool) (v : Nat) : Bool :=
  v == node 0 || v == node (if a then 4 else 5) ||
    v == node (if b then 6 else 7) || v == node (if d then 8 else 9)

theorem sample_fits (c : Config) (a b d : Bool) : (frame (view c)).eval (sample a b d) = true := by
  have small : (shownFrame c).eval (sample a b d) = true := by
    rcases c with ⟨cycle,broken⟩
    cases cycle <;> cases broken <;> cases a <;> cases b <;> cases d <;> decide +kernel
  exact (CNF.eval_eq_true_iff ..).mpr fun r h => (CNF.eval_eq_true_iff ..).mp small r ((binary_mem c r).mp h)

private theorem negative {c : Config} {z : Nat → Bool} (fit : (frame (view c)).eval z = true)
    (e : Edge) (used : e ∈ odd.map Realize.wire) : z e.1 = false ∨ z e.2 = false :=
  ((frame_exact ..).mp fit).1 e ((odd_mem c e).mpr used)

private theorem positive {c : Config} {z : Nat → Bool} (fit : (frame (view c)).eval z = true)
    (e : Edge) (seen : e ∈ (wires c).map Realize.wire) (used : e ∈ odd.map Realize.wire) :
    z e.1 = true ∨ z e.2 = true :=
  ((frame_exact ..).mp fit).2 e (List.mem_filter.mpr ⟨(table_mem_iff c e).mpr seen,
    adjacent_iff.mpr (.inl ((odd_mem c e).mpr used))⟩)

theorem fixed_values {c : Config} {z : Nat → Bool} (fit : (frame (view c)).eval z = true) :
    z (node 0) = true ∧ ∀ v ∈ frozen, z v = false := by
  have a := positive fit (node 0,node 1) (by rcases c with ⟨x,y⟩; cases x <;> cases y <;> decide) (by decide)
  have b := positive fit (node 0,node 2) (by rcases c with ⟨x,y⟩; cases x <;> cases y <;> decide) (by decide)
  have n := negative fit (node 1,node 2) (by decide)
  have top : z (node 0) = true := by
    cases h : z (node 0)
    · have x := a.resolve_left (by simp [h])
      have y := b.resolve_left (by simp [h])
      simp [x,y] at n
    · rfl
  refine ⟨top,fun v listed => ?_⟩
  simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at listed
  have nz : z (node 0) ≠ false := by simp [top]
  rcases listed with rfl | rfl | rfl
  · exact (negative fit (node 0,node 1) (by decide)).resolve_left nz
  · exact (negative fit (node 0,node 2) (by decide)).resolve_left nz
  · exact (negative fit (node 0,node 3) (by decide)).resolve_left nz

private theorem retained_names (c : Config) : remaining (prepare (view c)) = frozen ++ moving := by
  let s := prepare (view c)
  have selected : forced (build (frame (view c))) (node 0) true = true :=
    forced_exact.mpr fun _ fit => (fixed_values fit).1
  have fitting (v : Nat) (live : v ∈ frozen ++ moving) :
      sample false false false v = false ∨ sample true true true v = false := by
    have checks : (frozen ++ moving).all (fun v =>
        (sample false false false v == false) || (sample true true true v == false)) = true := by decide +kernel
    simpa only [Bool.or_eq_true,beq_iff_eq] using List.all_eq_true.mp checks v live
  have filter : names.filter (fun v => !forced s.2 v true) =
      names.filter (fun v => v != node 0) := by
    apply List.filter_congr
    intro v live
    rcases List.mem_cons.mp live with rfl | inside
    · change (!forced (build (frame (view c))) (node 0) true) = _
      rw [selected]
      rfl
    · have apart : v ≠ node 0 := fun h => (by decide : node 0 ∉ frozen ++ moving) (h ▸ inside)
      have kept : v ∈ remaining s := by
        by_contra deleted
        have source : v ∈ (erase (view c)).1 := by rw [exterior]; exact List.mem_cons_of_mem _ inside
        rcases fitting v inside with a | a
        · exact Bool.false_ne_true (a.symm.trans (removed_is_selected source deleted (sample_fits c false false false)))
        · exact Bool.false_ne_true (a.symm.trans (removed_is_selected source deleted (sample_fits c true true true)))
      exact (List.mem_filter.mp kept).2.trans (bne_iff_ne.mpr apart).symm
  change (erase (view c)).1.filter (fun v => !forced s.2 v true) = _
  rw [exterior]
  exact filter.trans (by decide +kernel)

theorem rigid_names (c : Config) : rigid (prepare (view c)) = frozen := by
  let s := prepare (view c)
  have normalized : (frozen ++ moving).filter (fun v => forced s.2 v false) =
      (frozen ++ moving).filter frozen.contains := by
    apply List.filter_congr
    intro v used
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    constructor
    · intro known
      rcases List.mem_append.mp used with hard | soft
      · exact hard
      · have all : moving.all (fun v => sample false false false v || sample true true true v) = true := by decide +kernel
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all v soft) with a | a
        · exact (Bool.false_ne_true ((forced_exact.mp known _ (sample_fits c false false false)).symm.trans a)).elim
        · exact (Bool.false_ne_true ((forced_exact.mp known _ (sample_fits c true true true)).symm.trans a)).elim
    · intro hard
      exact forced_exact.mpr (fun _ fit => (fixed_values fit).2 v hard)
  unfold rigid
  rw [retained_names]
  exact normalized.trans (by decide +kernel)

theorem mobile_names (c : Config) : mobile (prepare (view c)) = moving := by
  change ((remaining (prepare (view c))).filter fun v => !(rigid (prepare (view c))).contains v) = moving
  rw [retained_names,rigid_names]
  decide +kernel

private def startingEdges (c : Config) : List Edge := odd.map Realize.wire ++ (wires c).map Realize.wire

private theorem joint_mem (c : Config) (e : Edge) : e ∈ (joint (view c)).2 ↔ e ∈ startingEdges c := by
  simp only [joint,startingEdges,List.mem_append,odd_mem,table_mem_iff]

private def smallMobile : Graph := (moving,pairs.map Realize.wire ++ pairs.map Realize.wire)
private def smallRigid : Graph := (frozen,[(node 1,node 2)])

private theorem mobile_edges (c : Config) (e : Edge) :
    e ∈ (mobileGraph (prepare (view c))).2 ↔ e ∈ smallMobile.2 := by
  have exactSet (c : Config) :
      (startingEdges c).filter (fun e => moving.contains e.1 && moving.contains e.2) = smallMobile.2 := by
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  -- The positive active supports duplicate the three physical edges.
  change e ∈ (induce (joint (view c)) (mobile (prepare (view c)))).2 ↔ _
  rw [mobile_names,← exactSet c]
  simp only [induce,List.mem_filter,joint_mem]

private theorem rigid_edges (c : Config) (e : Edge) :
    e ∈ (rigidGraph (prepare (view c))).2 ↔ e ∈ smallRigid.2 := by
  have exactSet (c : Config) :
      (startingEdges c).filter (fun e => frozen.contains e.1 && frozen.contains e.2) = smallRigid.2 := by
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  change e ∈ (induce (joint (view c)) (rigid (prepare (view c)))).2 ↔ _
  rw [rigid_names,← exactSet c]
  simp only [induce,List.mem_filter,joint_mem]

private theorem connected_congr {g h : Graph} (edges : ∀ e, e ∈ g.2 ↔ e ∈ h.2) (r v : Nat) :
    Merge.connected g.2 r v = Merge.connected h.2 r v := by
  apply Bool.eq_iff_iff.mpr
  rw [Merge.connected_exact,Merge.connected_exact]
  exact ⟨TerminalCut.walk_mono (fun e used => (edges e).mp used),
    TerminalCut.walk_mono (fun e used => (edges e).mpr used)⟩

private theorem same_key_as {g h : Graph} (n : g.1 = h.1) (edges : ∀ e, e ∈ g.2 ↔ e ∈ h.2) (v : Nat) :
    key g v = key h v := by
  unfold key SignedPairs.PaletteQuotient.root
  rw [n,show Merge.connected g.2 v = Merge.connected h.2 v from funext (connected_congr edges v)]

private theorem same_zone_as {g h : Graph} (n : g.1 = h.1) (edges : ∀ e, e ∈ g.2 ↔ e ∈ h.2) (v : Nat) :
    zone g v = zone h v := by
  change g.1.filter (Merge.connected g.2 v) = h.1.filter (Merge.connected h.2 v)
  rw [n,show Merge.connected g.2 v = Merge.connected h.2 v from funext (connected_congr edges v)]

private theorem mobile_key (c : Config) (v : Nat) : key (mobileGraph (prepare (view c))) v = key smallMobile v :=
  same_key_as (mobile_names c) (mobile_edges c) v

private theorem rigid_key (c : Config) (v : Nat) : key (rigidGraph (prepare (view c))) v = key smallRigid v :=
  same_key_as (rigid_names c) (rigid_edges c) v

private def softTag (v : Nat) := if v < node 6 then node 4 else if v < node 8 then node 6 else node 8
private def hardTag (v : Nat) := if v < node 3 then node 1 else node 3

private theorem group_scope {g : Graph} {tag : Nat → Nat} {v : Nat} (live : v ∈ g.1)
    (path : ∀ x ∈ g.1,Merge.Walk g.2 (tag x) x)
    (stable : ∀ e ∈ g.2,tag e.1 = tag e.2) :
    zone g v = g.1.filter fun u => tag v == tag u := by
  apply List.filter_congr
  intro u h
  apply Bool.eq_iff_iff.mpr
  rw [Merge.connected_exact,beq_iff_eq]
  constructor
  · exact Merge.walk_eq tag (fun a b arc =>
      arc.elim (stable (a,b)) (fun he => (stable (b,a) he).symm))
  · intro same
    exact (TerminalCut.walk_reverse (path v live)).trans (same.symm ▸ path u h)

private theorem small_mobile_zone {v : Nat} (live : v ∈ moving) :
    zone smallMobile v = moving.filter fun u => softTag v == softTag u := by
  apply group_scope live
  · intro x used
    change x ∈ moving at used
    simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single (.inl (by decide))
    · exact .refl
    · exact .single (.inl (by decide))
    · exact .refl
    · exact .single (.inl (by decide))
  · intro e used
    have all : smallMobile.2.all (fun e => softTag e.1 == softTag e.2) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp all e used)

private theorem small_rigid_zone {v : Nat} (live : v ∈ frozen) :
    zone smallRigid v = frozen.filter fun u => hardTag v == hardTag u := by
  apply group_scope live
  · intro x used
    change x ∈ frozen at used
    simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact .refl
    · exact .single (.inl (by decide))
    · exact .refl
  · intro e used
    have all : smallRigid.2.all (fun e => hardTag e.1 == hardTag e.2) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp all e used)

private theorem key_of_zone (g : Graph) (v : Nat) : key g v = (zone g v).head?.getD v := by
  unfold key SignedPairs.PaletteQuotient.root
  change (List.find? (Merge.connected g.2 v) g.1).getD v =
    (g.1.filter (Merge.connected g.2 v)).head?.getD v
  rw [List.head?_filter]

private theorem soft_key_of {v : Nat} (live : v ∈ moving) : key smallMobile v = softTag v := by
  rw [key_of_zone,small_mobile_zone live]
  simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem hard_key_of {v : Nat} (live : v ∈ frozen) : key smallRigid v = hardTag v := by
  rw [key_of_zone,small_rigid_zone live]
  simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl <;> decide +kernel

private def smallSeams (c : Config) : List Edge :=
  ((((startingEdges c).flatMap directed).filter (fun e => moving.contains e.1 && frozen.contains e.2))
    |>.map (fun e => (softTag e.1,hardTag e.2))).dedup

private theorem normalized_seams (c : Config) (e : Edge) :
    e ∈ seams (prepare (view c)) ↔ e ∈ smallSeams c := by
  have stored (q : Edge) : q ∈ (joint (prepare (view c)).1).2 ↔ q ∈ startingEdges c := joint_mem c q
  simp only [seams,smallSeams,List.mem_dedup,List.mem_map,List.mem_filter,joins,joinKeys,
    mobile_names,rigid_names,mobile_key,rigid_key,List.mem_flatMap,stored]
  apply exists_congr
  intro q
  apply and_congr_right
  intro used
  have both := Bool.and_eq_true_iff.mp used.2
  rw [soft_key_of (List.contains_iff_mem.mp both.1),hard_key_of (List.contains_iff_mem.mp both.2)]

private def tree : List Edge :=
  [(node 4,node 1),(node 6,node 1),(node 6,node 3),(node 8,node 3)]

private def cycle : List Edge := (node 8,node 1) :: tree

private theorem tree_is_forest : SupportForest.Forest tree := by
  apply SupportForest.freeLabels_forest (by decide)
  intro label
  let a := label (node 4,node 1)
  let b := label (node 6,node 1)
  let c := label (node 6,node 3)
  let d := label (node 8,node 3)
  let color (v : Nat) :=
    if v == node 4 then a else if v == node 6 then b else if v == node 3 then b ^^ c
    else if v == node 8 then (b ^^ c) ^^ d else false
  refine ⟨color,fun e used => ?_⟩
  simp only [tree,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · change (a ^^ false) = a
    exact Bool.xor_false a
  · change (b ^^ false) = b
    exact Bool.xor_false b
  · change (b ^^ (b ^^ c)) = c
    cases b <;> cases c <;> rfl
  · change (((b ^^ c) ^^ d) ^^ (b ^^ c)) = d
    cases b <;> cases c <;> cases d <;> rfl

private theorem forest_down {es fs : List Edge} (isForest : SupportForest.Forest es)
    (unique : fs.Nodup) (subset : ∀ e ∈ fs,e ∈ es) : SupportForest.Forest fs := by
  apply SupportForest.freeLabels_forest unique
  intro labels
  obtain ⟨a,fit⟩ := SupportForest.forest_realizes isForest labels
  exact ⟨a,fun e h => fit e (subset e h)⟩

theorem detected_forest (broken : Bool) : SupportForest.Forest (seams (prepare (view (false,broken)))) := by
  apply forest_down tree_is_forest (seams_distinct _)
  intro e used
  have all : (smallSeams (false,broken)).all tree.contains = true := by
    cases broken <;> decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all e ((normalized_seams _ e).mp used))

theorem cyclic_gate (broken : Bool) : SupportForest.forestCheck (seams (prepare (view (true,broken)))) = false := by
  have blocked : ¬ SupportForest.Forest cycle := by
    rintro ⟨forbidden,_⟩
    have left : SupportForest.Linked tree (node 8) (node 3) := .rel _ _ (by decide)
    have middle : SupportForest.Linked tree (node 3) (node 6) := .symm _ _ (.rel _ _ (by decide))
    have right : SupportForest.Linked tree (node 6) (node 1) := .rel _ _ (by decide)
    exact forbidden (.trans _ _ _ left (.trans _ _ _ middle right))
  apply Bool.eq_false_iff.mpr
  intro passed
  have accepted := (SupportForest.forestCheck_exact (seams_distinct (prepare (view (true,broken))))).mp passed
  have all : cycle.all (smallSeams (true,broken)).contains = true := by
    cases broken <;> decide +kernel
  exact blocked (forest_down accepted (by decide) (fun e h =>
    (normalized_seams _ e).mpr (List.contains_iff_mem.mp (List.all_eq_true.mp all e h))))

theorem opposite {c : Config} {z : Nat → Bool} (fit : (frame (view c)).eval z = true)
    (e : Edge) (used : e ∈ pairs.map Realize.wire) : z e.2 = !z e.1 := by
  have inCore : e ∈ odd.map Realize.wire := by
    unfold odd
    rw [List.map_append]
    exact List.mem_append_right _ used
  have inBank : e ∈ (wires c).map Realize.wire := by
    unfold wires activeEdges
    simp only [List.map_append]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ used)))
  cases h : z e.1
  · simpa [h] using positive fit e inBank inCore
  · simpa [h] using negative fit e inCore

private theorem pair_bound {c : Config} {e : Edge} (used : e ∈ pairs.map Realize.wire) :
    AtMostTwoProjections (frame (view c)) [e.1,e.2] := by
  have apart : e.1 ≠ e.2 := by
    have all : (pairs.map Realize.wire).all (fun e => e.1 != e.2) = true := by decide +kernel
    exact bne_iff_ne.mp (List.all_eq_true.mp all e used)
  let set (bit : Bool) (v : Nat) := if v == e.1 then bit else !bit
  refine ⟨set false,set true,fun z fit => ?_⟩
  have all (v : Nat) (h : v ∈ [e.1,e.2]) : z v = set (z e.1) v := by
    rcases List.mem_pair.mp h with h | h
    · rw [h]
      simp [set]
    · rw [h]
      simpa only [set,beq_eq_false_iff_ne.mpr apart.symm,Bool.false_eq_true,ite_false] using opposite fit e used
  cases hz : z e.1
  · exact .inl (by simpa only [hz] using all)
  · exact .inr (by simpa only [hz] using all)

theorem local_bound (c : Config) : ∀ r ∈ keys (mobileGraph (prepare (view c))),
    AtMostTwoProjections (frame (view c)) (zone (mobileGraph (prepare (view c))) r) := by
  intro r listed
  have source := listed_key_live listed
  change r ∈ mobile (prepare (view c)) at source
  rw [mobile_names] at source
  rw [same_zone_as (mobile_names c) (mobile_edges c) r]
  have pick (r : Nat) (used : r ∈ moving) :
      ∃ e ∈ pairs.map Realize.wire, zone smallMobile r = [e.1,e.2] := by
    rw [small_mobile_zone used]
    simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(node 4,node 5),by decide,by decide +kernel⟩
    · exact ⟨(node 4,node 5),by decide,by decide +kernel⟩
    · exact ⟨(node 6,node 7),by decide,by decide +kernel⟩
    · exact ⟨(node 6,node 7),by decide,by decide +kernel⟩
    · exact ⟨(node 8,node 9),by decide,by decide +kernel⟩
    · exact ⟨(node 8,node 9),by decide,by decide +kernel⟩
  obtain ⟨e,used,eq⟩ := pick r source
  exact eq.symm ▸ pair_bound used

private def shades (v : Nat) : Bool := v == node 2 || v == node 3 || v == node 6 || v == node 8

private theorem example_sat :
    ∃ z d : Nat → Bool,(frame (view (false,false))).eval z = true ∧ ResidualSigns (view (false,false)) z d := by
  let z := sample false false false
  have oddOk : (odd.map Realize.wire).all
      (fun e => decide (z e.1 = false → z e.2 = false → shades e.1 ≠ shades e.2)) = true := by decide +kernel
  have evenOk : ((wires (false,false)).map Realize.wire).all
      (fun e => decide (z e.1 = false → z e.2 = false → shades e.1 = shades e.2)) = true := by decide +kernel
  exact ⟨z,shades,sample_fits (false,false) false false false,
    fun e h => of_decide_eq_true (List.all_eq_true.mp oddOk e ((odd_mem _ e).mp h)),
    fun e h => of_decide_eq_true (List.all_eq_true.mp evenOk e ((table_mem_iff _ e).mp h))⟩

theorem broken_model (cyclic : Bool) :
    ¬ ∃ z d : Nat → Bool,(frame (view (cyclic,true))).eval z = true ∧ ResidualSigns (view (cyclic,true)) z d := by
  rintro ⟨z,d,fit,tint⟩
  have off := (fixed_values fit).2
  have a := off (node 1) (by decide)
  have b := off (node 2) (by decide)
  have apart := tint.1 (node 1,node 2) ((odd_mem _ _).mpr (by decide)) a b
  have links {v : Nat} (value : z v = false) (left : (node 1,v) ∈ (wires (cyclic,true)).map Realize.wire)
      (right : (node 2,v) ∈ (wires (cyclic,true)).map Realize.wire) : False :=
    apart ((tint.2 (node 1,v) ((table_mem_iff _ _).mpr left) a value).trans
      (tint.2 (node 2,v) ((table_mem_iff _ _).mpr right) b value).symm)
  cases tag : z (node 4)
  · exact links tag (by cases cyclic <;> decide) (by cases cyclic <;> decide)
  · have eq := opposite fit (node 4,node 5) (by decide)
    exact links (v := node 5) (by simpa only [tag,Bool.not_true] using eq)
      (by cases cyclic <;> decide) (by cases cyclic <;> decide)

private theorem resolved {p : Erase.Pattern} {b : Bool} (safe : SupportForest.Forest (seams (prepare p)))
    (bound : ∀ r ∈ keys (mobileGraph (prepare p)),
      AtMostTwoProjections (frame p) (zone (mobileGraph (prepare p)) r))
    (meaning : b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d) :
    solvePrepared (prepare p) = some b := by
  obtain ⟨answer,hit⟩ := solve_prepared_total safe bound
  have same : answer = b := Bool.eq_iff_iff.mpr ((solve_prepared_exact hit).trans meaning.symm)
  exact same ▸ hit

private theorem forest_accepts : solvePrepared (prepare (view (false,false))) = some true :=
  @resolved (view (false,false)) true (detected_forest false) (local_bound (false,false))
    ⟨fun _ => example_sat,fun _ => rfl⟩

attribute [local irreducible] seams solvePrepared mobileGraph view in
private theorem forest_rejects : solvePrepared (prepare (view (false,true))) = some false := by
  have meaning : (false : Bool) = true ↔
      ∃ z d : Nat → Bool,(frame (view (false,true))).eval z = true ∧ ResidualSigns (view (false,true)) z d :=
    iff_of_false Bool.false_ne_true (broken_model false)
  exact @resolved (view (false,true)) false (detected_forest true) (local_bound (false,true)) meaning

theorem verdicts : attempt (graph (false,false),0) = some true ∧ attempt (graph (false,true),0) = some false := by
  have go (c : Config) : attempt (graph c,0) = solvePrepared (prepare (view c)) :=
    ite_eq_left (show shape (view c) = true from Realize.view_shape (ordered c))
  exact ⟨(go (false,false)).trans forest_accepts,(go (false,true)).trans forest_rejects⟩

theorem cycle_withholds (broken : Bool) : attempt (graph (true,broken),0) = none := by
  have good : shape (view (true,broken)) = true := Realize.view_shape (ordered (true,broken))
  have alive : ¬ (build (frame (view (true,broken)))).1 = true := fun h =>
    (conflict_exact (frame_width _)).mp h ⟨_,sample_fits (true,broken) false false false⟩
  change (if shape (view (true,broken)) then solvePrepared (prepare (view (true,broken))) else none) = _
  rw [ite_eq_left good]
  change (if (build (frame (view (true,broken)))).1 then some false
    else if SupportForest.forestCheck (seams (prepare (view (true,broken)))) then _ else none) = _
  simp only [ite_eq_right alive,cyclic_gate,Bool.false_eq_true,ite_false]

theorem mobile_member {c : Config} {r v : Nat} (live : v ∈ mobile (prepare (view c)))
    (inside : v ∈ patch (prepare (view c)) r) : v ∈ zone (mobileGraph (prepare (view c))) r := by
  rcases List.mem_append.mp inside with known | other
  · exact known
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp other
    exact (mobile_not_rigid live (zone_rigid h)).elim

private theorem avoids_one {ns : List Nat} (h : ns ∈ board (prepare (view (true,false)))) :
    node 8 ∉ ns ∨ node 6 ∉ ns := by
  rcases List.mem_append.mp h with left | right
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    exact .inl fun h => (by decide : node 8 ∉ frozen) (rigid_names _ ▸ zone_rigid h)
  · obtain ⟨r,live,rfl⟩ := List.mem_map.mp right
    have root : r ∈ mobile (prepare (view (true,false))) := listed_key_live live
    have left : node 8 ∈ mobile (prepare (view (true,false))) := by rw [mobile_names]; decide
    have right : node 6 ∈ mobile (prepare (view (true,false))) := by rw [mobile_names]; decide
    let narrow := zone smallMobile r
    have narrowEq : zone (mobileGraph (prepare (view (true,false)))) r = narrow :=
      same_zone_as (mobile_names _) (mobile_edges _) r
    have small : node 8 ∉ narrow ∨ node 6 ∉ narrow := by
      rw [mobile_names] at root
      dsimp only [narrow]
      rw [small_mobile_zone root]
      simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at root
      rcases root with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact small.imp (fun miss seen => miss (narrowEq ▸ mobile_member left seen))
      (fun miss seen => miss (narrowEq ▸ mobile_member right seen))

theorem cycle_local_models :
    ∀ ns ∈ board (prepare (view (true,false))),
      ∃ d, ProjectedModel (view (true,false),ns) (sample false false false) d := by
  let z := sample false false false
  let alternate (v : Nat) := v == node 2
  have localFit (d : Nat → Bool) (ns : List Nat) (skip : Edge) (absent : skip.2 ∉ ns)
      (oddOk : (odd.map Realize.wire).all
        (fun e => decide (z e.1 = false → z e.2 = false → d e.1 ≠ d e.2)) = true)
      (evenOk : ((wires (true,false)).map Realize.wire).all
        (fun e => decide (e ≠ skip → z e.1 = false → z e.2 = false → d e.1 = d e.2)) = true) :
      ProjectedModel (view (true,false),ns) z d := by
    refine ⟨sample_fits (true,false) false false false,(Feedback.system_exact ..).mpr ⟨?_,?_⟩⟩
    · intro e seen a b
      have x : e.1 ∈ ns ∧ z e.1 = false := by simpa [localOff] using a
      have y : e.2 ∈ ns ∧ z e.2 = false := by simpa [localOff] using b
      exact of_decide_eq_true (List.all_eq_true.mp oddOk e ((odd_mem _ e).mp seen)) x.2 y.2
    · intro e seen a b
      have x : e.1 ∈ ns ∧ z e.1 = false := by simpa [localOff] using a
      have y : e.2 ∈ ns ∧ z e.2 = false := by simpa [localOff] using b
      have distinct : e ≠ skip := fun eq => absent (eq ▸ y.1)
      exact of_decide_eq_true (List.all_eq_true.mp evenOk e ((table_mem_iff _ e).mp seen)) distinct x.2 y.2
  intro ns used
  rcases avoids_one used with left | right
  · exact ⟨shades,localFit shades ns (node 1,node 8) left (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨alternate,localFit alternate ns (node 2,node 6) right (by decide +kernel) (by decide +kernel)⟩

theorem cycle_global_conflict :
    ¬ ∃ d, ResidualSigns (view (true,false)) (sample false false false) d := by
  rintro ⟨d,tint⟩
  have odd := tint.1 (node 1,node 2) ((odd_mem _ _).mpr (by decide)) (by decide) (by decide)
  have b1 := tint.2 (node 2,node 6) ((table_mem_iff _ _).mpr (by decide)) (by decide) (by decide)
  have b2 := tint.2 (node 3,node 6) ((table_mem_iff _ _).mpr (by decide)) (by decide) (by decide)
  have c1 := tint.2 (node 3,node 8) ((table_mem_iff _ _).mpr (by decide)) (by decide) (by decide)
  have c2 := tint.2 (node 1,node 8) ((table_mem_iff _ _).mpr (by decide)) (by decide) (by decide)
  exact odd (c2.trans (c1.symm.trans (b2.trans b1.symm)))

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Controls
