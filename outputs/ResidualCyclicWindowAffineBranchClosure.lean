import ResidualCyclicWindowAffineTwoBitContractionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn Board)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names outsideRows mem_outside)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open TwoBitContraction (reuse_exact render menu menu_size readouts rim exteriorPair shift shrink)

set_option maxHeartbeats 2800000
set_option maxRecDepth 16500

def names (s : State) : Names := (XORSAT.labels s.1 ++ s.2.vars).dedup

def Uses (ns : Names) (s : State) : Prop := LeafContraction.within ns s.1 ∧ s.2.vars ⊆ ns

def NewRowsShort (after before : CNF Nat) : Prop :=
  ∀ r ∈ after,r ∈ before ∨ r.length ≤ 2

theorem names_nodup (s : State) : (names s).Nodup :=
  List.nodup_dedup _

theorem names_fit (s : State) : Uses (names s) s := by
  constructor
  · intro e he v hv
    exact List.mem_dedup.mpr (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))
  · intro v hv
    exact List.mem_dedup.mpr (List.mem_append_right _ hv)

private theorem layout_scope {ns : Names} {s : State} (uses : Uses ns s)
    {g : Names} (seen : g ∈ Marginal.layout s) : g ⊆ ns := by
  intro v hv
  have listed := Cofactor.Blocks.block_scope
    (TwoTerminal.SignedIncidence.Components.discover_mem.mp seen) hv
  have label : v ∈ (Marginal.ambient s).vars :=
    CNF.mem_distinctVars.mp (by simpa [ClosedComponentSqueeze.allNames,Joint.scaffold] using
      (List.mem_filter.mp listed).1)
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp label
  rcases List.mem_append.mp hr with row | tagged
  · exact uses.2 (CNF.mem_vars.mpr ⟨r,row,b,hb⟩)
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp tagged
    have same : v = w := by simp at hb; aesop
    subst w
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hw
    exact uses.1 e he hv

private theorem axes_scope {ns g : Names} {s : State} {p : Pair.Axes}
    (uses : Uses ns s) (built : CutStream.axes s.1 g = some p) : p.1.vars ⊆ ns ∧ p.2.vars ⊆ ns := by
  have fit (e : Eqn) (found : e = Pair.pad ∨ e ∈ CutStream.cutRows s.1 g) : e.vars ⊆ ns := by
    rcases found with rfl | listed
    · exact fun _ h => (List.not_mem_nil h).elim
    · exact uses.1 e (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist _ s.1).subset listed))
  obtain ⟨l,r⟩ := Pair.pack_support built
  exact ⟨fit p.1 l,fit p.2 r⟩

private theorem exterior_scope {ns g : Names} {p : Pair.Axes} {xy : Nat × Nat}
    (left : p.1.vars ⊆ ns) (right : p.2.vars ⊆ ns)
    (hit : exteriorPair g p = some xy) : xy.1 ∈ ns ∧ xy.2 ∈ ns := by
  have fit (e : Eqn) (known : e.vars ⊆ ns) : rim g e ⊆ ns :=
    fun _ h => known (List.mem_filter.mp h).1
  unfold exteriorPair at hit
  have l := fit p.1 left
  have r := fit p.2 right
  generalize rim g p.1 = xs at l hit
  generalize rim g p.2 = ys at r hit
  rcases xs with _ | ⟨x,_ | ⟨x',xs⟩⟩ <;> rcases ys with _ | ⟨y,_ | ⟨y',ys⟩⟩ <;> cases hit
  exact ⟨l (by simp),r (by simp)⟩

private theorem menu_scope {ns : Names} {xy : Nat × Nat} (left : xy.1 ∈ ns) (right : xy.2 ∈ ns)
    (t : TwoBitContraction.Table) : Uses ns (menu xy t) := by
  have choose (a : Bool) : TwoBitContraction.name xy a ∈ ns := by
    cases a
    · exact left
    · exact right
  constructor
  · intro e he v hv
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact choose b
  · intro v hv
    obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,_,hl⟩ := List.mem_map.mp hb
    have eq : TwoBitContraction.name xy l.1 = v := congrArg Prod.fst hl
    exact eq ▸ choose l.1

private theorem projected_scope {ns g : Names} {s : State} (uses : Uses ns s) :
    LeafContraction.within ns (AffineRows.project s.1 g) := by
  intro e he v hv
  have found := (AffineRows.project_board s.1 g e he).subset hv
  obtain ⟨old,oldRow,oldVar⟩ := XORSAT.mem_labels.mp found
  exact uses.1 old oldRow oldVar

private theorem summary_shape {ns : Names} {s : State} {g : Names} {out : State}
    {p : Pair.Axes} {t : TwoBitContraction.Table} (uses : Uses ns s)
    (region : g ∈ Marginal.layout s) (built : CutStream.axes s.1 g = some p)
    (hit : render s g p t = some out) :
    Uses ns out ∧ out.1.length ≤ s.1.length + 4 ∧ NewRowsShort out.2 s.2 := by
  have board := AffineRows.project_length s.1 g
  have axes := axes_scope uses built
  have joins (m : State) (menuUses : Uses ns m) (size : m.1.length ≤ 2)
      (short : ∀ r ∈ m.2,r.length ≤ 2) (extra : Rows) (extraUses : LeafContraction.within ns extra)
      (budget : extra.length ≤ 2) :
      Uses ns (AffineRows.project s.1 g ++ extra ++ m.1,outsideRows s.2 g ++ m.2) ∧
        (AffineRows.project s.1 g ++ extra ++ m.1).length ≤ s.1.length + 4 ∧
        NewRowsShort (outsideRows s.2 g ++ m.2) s.2 := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with base | add
      · rcases List.mem_append.mp base with proj | wires
        · exact projected_scope uses e proj
        · exact extraUses e wires
      · exact menuUses.1 e add
    · intro v hv
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
      rcases List.mem_append.mp hr with old | add
      · exact uses.2 (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,b,hb⟩)
      · exact menuUses.2 (CNF.mem_vars.mpr ⟨r,add,b,hb⟩)
    · simp only [List.length_append]
      omega
    · intro r hr
      rcases List.mem_append.mp hr with old | add
      · exact Or.inl (mem_outside.mp old).1
      · exact Or.inr (short r add)
  unfold render at hit
  cases direct : exteriorPair g p with
  | some xy =>
    simp only [direct,Option.some.injEq] at hit
    subst out
    obtain ⟨x,y⟩ := exterior_scope axes.1 axes.2 direct
    have facts := menu_size xy (shift (p.1.rhs,p.2.rhs) t)
    simpa only [TwoBitContraction.contractDirect,List.append_nil] using
      joins _ (menu_scope x y _) facts.1 facts.2.2 [] (by simp [LeafContraction.within]) (by decide)
  | none =>
    simp only [direct] at hit
    obtain ⟨xy,reused,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨x,y,_⟩ := reuse_exact reused
    have inNS := layout_scope uses region
    have fit (e : Eqn) (src : e.vars ⊆ ns) (n : Nat) (hn : n ∈ ns) :
        (TwoBitContraction.readout g e n).vars ⊆ ns := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | more
      · exact hn
      · exact src (List.mem_filter.mp more).1
    have wires : LeafContraction.within ns (readouts g p xy) := by
      intro e he
      simp only [readouts,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact fit p.1 axes.1 xy.1 (inNS x)
      · exact fit p.2 axes.2 xy.2 (inNS y)
    have facts := menu_size xy t
    exact joins _ (menu_scope (inNS x) (inNS y) _) facts.1 facts.2.2 _ wires (by rfl)

theorem twoBit_shape {cap : Nat} {ns : Names} {s out : State} (uses : Uses ns s)
    (hit : TwoBitContraction.pick cap s = some out) :
    Uses ns out ∧ out.1.length ≤ s.1.length + 4 ∧
      out.2.length < s.2.length ∧ NewRowsShort out.2 s.2 := by
  obtain ⟨g,region,ran⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨p,built,replied⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨t,_,rendered⟩ := Option.bind_eq_some_iff.mp replied
  obtain ⟨w,shown,accepted⟩ := Option.bind_eq_some_iff.mp rendered
  by_cases less : w.2.length < s.2.length
  · have eq : w = out := by simpa [shrink,less] using accepted
    subst out
    obtain ⟨retained,count,body⟩ := summary_shape uses region built shown
    exact ⟨retained,count,less,body⟩
  · simp [shrink,less] at accepted

theorem normalize_exact {ns : Names} (unique : ns.Nodup) {s : State}
    (fits : LeafContraction.within ns s.1) :
    Satisfiable (AffineRows.normalize ns s.1,s.2) ↔ Satisfiable s := by
  apply exists_congr
  intro a
  change (LeafContraction.projectWith ns s.1 []).Holds a ∧ s.2.eval a = true ↔ _
  rw [LeafContraction.projectWith_exact unique fits]
  constructor
  · rintro ⟨⟨b,same,valid⟩,body⟩
    have eq : b = a := funext fun v => same v List.not_mem_nil
    exact ⟨eq ▸ valid,body⟩
  · rintro ⟨valid,body⟩
    exact ⟨⟨a,fun _ _ => rfl,valid⟩,body⟩

#print axioms names_fit
#print axioms twoBit_shape
#print axioms normalize_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure
