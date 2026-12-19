import ResidualCyclicWindowAffineLiftedBranch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names outsideRows mem_outside)
open TernaryMixedRelation (Table)
open ThreeBitBranch (Axes Ports axes axes_rows readouts aliasSummary outsidePorts exterior_data replace)
open BranchClosure (Uses NewRowsShort normalized)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3500000
set_option maxRecDepth 17500

def weight (s : State) : Nat := s.2.length + (BranchClosure.names s).length

def accept (s next : State) : Option State :=
  if weight next < weight s then some next else none

def finish (s : State) (g : Names) (p : Axes) (t : Table) : Option State :=
  (choose g p).bind fun k =>
    let raw := replace s g (compiled g p t k)
    accept s (normalized (BranchClosure.names raw) raw)

def atAxes (cap : Nat) (s : State) (g : Names) (p : Axes) : Option State :=
  let r := ThreeBitBranch.replies cap s g p
  if ThreeBitBranch.Encoding.complete r then finish s g p (ThreeBitBranch.Encoding.admitted r) else none

def offer (cap : Nat) (s : State) (g : Names) : Option State :=
  if (TwoTerminal.localRows s.2 g).isEmpty then none
  else (axes s.1 g).bind (atAxes cap s g)

def pick (cap : Nat) (s : State) : Option State :=
  (Marginal.layout s).findSome? (offer cap s)

theorem names_subset {ns : Names} {s : State} (fit : Uses ns s) : BranchClosure.names s ⊆ ns := by
  intro v hv
  rcases List.mem_append.mp (List.mem_dedup.mp hv) with aff | ord
  · obtain ⟨e,he,visible⟩ := XORSAT.mem_labels.mp aff
    exact fit.1 e he visible
  · exact fit.2 ord

private theorem layout_scope {ns : Names} {s : State} (uses : Uses ns s) {g : Names}
    (seen : g ∈ Marginal.layout s) : g ⊆ ns := by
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

private theorem axis_scope {ns g : Names} {s : State} {p : Axes}
    (uses : Uses ns s) (built : axes s.1 g = some p) :
    p.1.vars ⊆ ns ∧ p.2.1.vars ⊆ ns ∧ p.2.2.vars ⊆ ns := by
  have one (e : Eqn) (used : e ∈ ThreeBitBranch.rows p) : e.vars ⊆ ns := by
    rw [← axes_rows built] at used
    exact uses.1 e (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist _ s.1).subset used))
  exact ⟨one _ (by simp [ThreeBitBranch.rows]),one _ (by simp [ThreeBitBranch.rows]),
    one _ (by simp [ThreeBitBranch.rows])⟩

private theorem compiled_scope {ns : Names} {s : State} {g : Names} {p : Axes} {k : Chart} {t : Table}
    (uses : Uses ns s) (listed : g ∈ Marginal.layout s) (built : axes s.1 g = some p) (selected : Chosen g p k) :
    Uses ns (compiled g p t k) := by
  have inside := layout_scope uses listed
  have fit := axis_scope uses built
  have onRim (e : Eqn) (v : Nat) (good : e.vars ⊆ ns) (haveOne : TwoBitContraction.rim g e = [v]) : v ∈ ns :=
    good (List.mem_filter.mp (haveOne.symm ▸ List.mem_singleton_self v)).1
  have fitsPorts : AffineScopedShortening.labels k.1.1 ⊆ ns := by
    intro v hv
    simp only [AffineScopedShortening.labels,List.mem_cons,List.not_mem_nil,or_false] at hv
    by_cases direct : k.2 = true
    · have found : outsidePorts g p = some k.1.1 := by simpa only [direct,ite_true] using selected.ports
      obtain ⟨x,y,z⟩ := exterior_data found
      rcases hv with rfl | rfl | rfl
      · exact onRim _ _ fit.1 x
      · exact onRim _ _ fit.2.1 y
      · exact onRim _ _ fit.2.2 z
    · have found : Internal g k.1.1 := by simpa only [ite_eq_right direct] using selected.ports
      rcases hv with rfl | rfl | rfl
      · exact inside found.1
      · exact inside found.2.1
      · exact inside found.2.2.1
  have fitsNames : TernaryMixedRelation.Lift.names k.1 ⊆ ns := by
    intro v hv
    rcases List.mem_append.mp hv with p | a
    · exact fitsPorts p
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl | rfl
      · exact inside selected.left
      · exact inside selected.right
  let core := (TernaryMixedRelation.Lift.compile k.1 (tableFor p t k)).2
  have base : Uses ns core := by
    have support := TernaryMixedRelation.Lift.compile_support k.1 (tableFor p t k)
    refine ⟨fun e he _ hv => fitsNames (support.1 e he _ hv),?_⟩
    intro v hv
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
    exact fitsNames (support.2 r hr (v,b) hb)
  by_cases direct : k.2 = true
  · simpa only [compiled,direct,ite_true] using base
  · simp only [compiled,ite_eq_right direct,aliasSummary]
    refine ⟨?_,base.2⟩
    have readoutFit (e : Eqn) (root : Nat) (localFit : root ∈ ns) (outsideFit : e.vars ⊆ ns) :
        (TwoBitContraction.readout g e root).vars ⊆ ns := by
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · exact h ▸ localFit
      · exact outsideFit (List.mem_filter.mp h).1
    intro e he
    rcases List.mem_append.mp he with ties | fromCore
    · simp only [readouts,List.mem_cons,List.not_mem_nil,or_false] at ties
      rcases ties with rfl | rfl | rfl
      · exact readoutFit _ _ (fitsPorts (by simp [AffineScopedShortening.labels])) fit.1
      · exact readoutFit _ _ (fitsPorts (by simp [AffineScopedShortening.labels])) fit.2.1
      · exact readoutFit _ _ (fitsPorts (by simp [AffineScopedShortening.labels])) fit.2.2
    · exact base.1 e fromCore

private theorem replacement_shape {ns : Names} {s : State} {g : Names} {p : Axes} {k : Chart} {t : Table}
    (uses : Uses ns s) (listed : g ∈ Marginal.layout s) (built : axes s.1 g = some p) (selected : Chosen g p k) :
    let after := replace s g (compiled g p t k)
    Uses ns after ∧ after.1.length ≤ s.1.length + 5 ∧ NewRowsShort after.2 s.2 := by
  have fit := compiled_scope uses listed built (t := t) selected
  have narrow := compiled_width g p t k
  have count := compiled_rows g p t k
  have proj := AffineRows.project_length s.1 g
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with projected | summary
    · intro v hv
      obtain ⟨source,used,there⟩ := XORSAT.mem_labels.mp ((AffineRows.project_board s.1 g e projected).subset hv)
      exact uses.1 source used there
    · exact fit.1 e summary
  · intro v hv
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
    rcases List.mem_append.mp hr with old | new
    · exact uses.2 (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,b,hb⟩)
    · exact fit.2 (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp new).1,b,hb⟩)
  · change (AffineRows.project s.1 g ++ (compiled g p t k).1).length ≤ s.1.length + 5
    simp only [List.length_append]
    omega
  · intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact .inl (mem_outside.mp old).1
    · exact .inr (narrow r (List.mem_filter.mp new).1)

structure Progress (s u : State) : Prop where
  exact' : (∀ r ∈ s.2,r.length ≤ 2) → (Satisfiable u ↔ Satisfiable s)
  support : BranchClosure.names u ⊆ BranchClosure.names s
  ordered : ∀ e ∈ u.1,e.vars.Nodup
  rows : u.1.length ≤ s.1.length + 5
  narrow : NewRowsShort u.2 s.2
  decreases : weight u < weight s

attribute [local irreducible] axes ThreeBitBranch.replies ThreeBitBranch.Encoding.complete
    ThreeBitBranch.Encoding.admitted choose compiled replace in
theorem pick_progress {cap : Nat} {s u : State} (hit : pick cap s = some u) : Progress s u := by
  obtain ⟨g,region,ran⟩ := List.exists_of_findSome?_eq_some hit
  by_cases any : (TwoTerminal.localRows s.2 g).isEmpty = true
  · simp [offer,any] at ran
  · have issued : (axes s.1 g).bind (atAxes cap s g) = some u := by simpa only [offer,ite_eq_right any] using ran
    obtain ⟨p,built,done⟩ := Option.bind_eq_some_iff.mp issued
    let reports := ThreeBitBranch.replies cap s g p
    let t := ThreeBitBranch.Encoding.admitted reports
    by_cases complete : ThreeBitBranch.Encoding.complete reports = true
    · have confirmed : ThreeBitBranch.Encoding.complete (ThreeBitBranch.replies cap s g p) = true := complete
      have chose : finish s g p t = some u := by simpa only [atAxes,confirmed,ite_true] using done
      obtain ⟨k,chosen,allowed⟩ := Option.bind_eq_some_iff.mp chose
      let raw := replace s g (compiled g p t k)
      let out := normalized (BranchClosure.names raw) raw
      have checked : accept s out = some u := allowed
      by_cases less : weight out < weight s
      · have eq : out = u := by simpa [accept,less] using checked
        subst u
        have selected := choose_data chosen
        obtain ⟨scope,affine,short⟩ := replacement_shape (t := t) (BranchClosure.names_fit s) region built selected
        have board := AffineRows.normalize_board (BranchClosure.names raw) raw.1
        have namesOut : Uses (BranchClosure.names raw) out :=
          ⟨fun e he => (board e he).subset,(BranchClosure.names_fit raw).2⟩
        refine ⟨?_,fun _ hv => (names_subset scope) (names_subset namesOut hv),?_,
          (AffineRows.normalize_length (BranchClosure.names raw) raw.1).trans affine,short,less⟩
        · intro width
          have inside := CutStream.layout_local region
          exact (BranchClosure.normalize_exact (BranchClosure.names_nodup raw) (BranchClosure.names_fit raw).1).trans
            (ThreeBitBranch.replace_exact built inside (ThreeBitBranch.replies_exact inside width complete)
              (compiled_exact built selected))
        · exact fun e he => (board e he).nodup (BranchClosure.names_nodup raw)
      · simp [accept,less] at checked
    · have impossible : ThreeBitBranch.Encoding.complete (ThreeBitBranch.replies cap s g p) ≠ true := complete
      simp [atAxes,impossible] at done

def tick (cap : Nat) (s : BranchClosure.Stage) : BranchClosure.Stage :=
  if s.2 then s else (pick cap s.1).elim (s.1,true) fun next => (next,false)

def run (cap : Nat) (s : State) : BranchClosure.Stage := (tick cap)^[weight s] (BranchClosure.start s)

structure Bounds (s : State) (spent : Nat) (p : BranchClosure.Stage) : Prop where
  support : BranchClosure.names p.1 ⊆ BranchClosure.names s
  ordered : ∀ e ∈ p.1.1,e.vars.Nodup
  rows : p.1.1.length ≤ s.1.length + 5 * spent
  narrow : NewRowsShort p.1.2 s.2
  weight_le : weight p.1 ≤ weight s

private theorem tick_bound {cap spent : Nat} {s : State} {p : BranchClosure.Stage}
    (now : Bounds s spent p) : Bounds s (spent+1) (tick cap p) := by
  have keep : Bounds s (spent+1) p :=
    ⟨now.support,now.ordered,by have h := now.rows; omega,now.narrow,now.weight_le⟩
  cases sealed : p.2 with
  | true => simpa [tick,sealed] using keep
  | false =>
    cases moved : pick cap p.1 with
    | none =>
      have rest : Bounds s (spent+1) (p.1,true) :=
        ⟨keep.support,keep.ordered,keep.rows,keep.narrow,keep.weight_le⟩
      simpa [tick,sealed,moved] using rest
    | some u =>
      have shape := pick_progress moved
      have fit : Bounds s (spent+1) (u,false) :=
        ⟨fun _ hv => now.support (shape.support hv),shape.ordered,
          by
            change u.1.length ≤ s.1.length + 5 * (spent+1)
            have a := shape.rows
            have b := now.rows
            omega,
          shape.narrow.trans now.narrow,shape.decreases.le.trans now.weight_le⟩
      simpa [tick,sealed,moved] using fit

theorem start_bound (s : State) : Bounds s 0 (BranchClosure.start s) := by
  have supports := names_subset (BranchClosure.start_fits s).uses
  have count := (BranchClosure.names_nodup (BranchClosure.start s).1).length_le_of_subset supports
  refine ⟨supports,?_,?_,fun _ h => Or.inl h,?_⟩
  · exact fun e he => ((BranchClosure.start_fits s).1 e he).nodup (BranchClosure.names_nodup s)
  · simpa [BranchClosure.start,normalized] using AffineRows.normalize_length (BranchClosure.names s) s.1
  · exact Nat.add_le_add_left count s.2.length

theorem iter_bound (cap : Nat) (s : State) (i : Nat) :
    Bounds s i ((tick cap)^[i] (BranchClosure.start s)) := by
  induction i with
  | zero => exact start_bound s
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tick_bound ih

private theorem tick_exact {cap : Nat} {p : BranchClosure.Stage}
    (width : ∀ r ∈ p.1.2,r.length ≤ 2) :
    Satisfiable (tick cap p).1 ↔ Satisfiable p.1 := by
  cases h : p.2 with
  | true => simp [tick,h]
  | false =>
    cases offered : pick cap p.1 with
    | none => simp [tick,h,offered]
    | some s => simpa [tick,h,offered] using (pick_progress offered).exact' width

theorem run_exact (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (run cap s).1 ↔ Satisfiable s := by
  have loops (n : Nat) : Satisfiable ((tick cap)^[n] (BranchClosure.start s)).1 ↔ Satisfiable s := by
    induction n with
    | zero => exact BranchClosure.start_exact s
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_exact ((iter_bound cap s n).narrow.width width)).trans ih
  exact loops (weight s)

theorem run_width (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    ∀ r ∈ (run cap s).1.2,r.length ≤ 2 :=
  (iter_bound cap s (weight s)).narrow.width width

private theorem tick_seal {cap : Nat} {s : BranchClosure.Stage}
    (why : s.2 = true → pick cap s.1 = none) :
    (tick cap s).2 = true → pick cap (tick cap s).1 = none := by
  cases h : s.2 with
  | true => simpa [tick,h] using why
  | false => cases moved : pick cap s.1 <;> simp [tick,h,moved]

private theorem iteration_live (cap : Nat) (p : BranchClosure.Stage) (n : Nat)
    (still : ((tick cap)^[n] p).2 = false) : weight ((tick cap)^[n] p).1 + n ≤ weight p.1 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at still ⊢
    have sole : (tick cap p).2 = false := by
      cases b : (tick cap p).2
      · rfl
      · have fixed {q : BranchClosure.Stage} (h : q.2 = true) : tick cap q = q := by
          simp only [tick,h,ite_true]
        have same := fixed b
        rw [Function.iterate_fixed same n,b] at still
        contradiction
    have rest := ih _ still
    have smaller : weight (tick cap p).1 < weight p.1 := by
      cases h : p.2 with
      | true => simp [tick,h] at sole
      | false =>
        cases moved : pick cap p.1 with
        | none => simp [tick,h,moved] at sole
        | some out => simpa [tick,h,moved] using (pick_progress moved).decreases
    omega

theorem run_fixed (cap : Nat) (s : State) : pick cap (run cap s).1 = none := by
  cases h : (run cap s).2 with
  | true =>
    have fixed (n : Nat) : ((tick cap)^[n] (BranchClosure.start s)).2 = true →
        pick cap (((tick cap)^[n] (BranchClosure.start s)).1) = none := by
      induction n with
      | zero => simp [BranchClosure.start]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact tick_seal ih
    exact fixed (weight s) h
  | false =>
    have budget : weight (run cap s).1 + weight s ≤ weight (BranchClosure.start s).1 :=
      iteration_live cap _ (weight s) h
    have beginning := (start_bound s).weight_le
    cases move : pick cap (run cap s).1 with
    | none => rfl
    | some out => have less := (pick_progress move).decreases; omega

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  let stable := (BranchClosure.run cap s).1
  ThreeBitBranch.solveResidual cap (run cap stable).1

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s :=
  let stable := BranchClosure.run_width cap s width
  ((ThreeBitBranch.solveResidual_exact (run_width cap _ stable) hit).trans (run_exact cap _ stable)).trans
    (BranchClosure.run_exact cap s width)

def branch (cap n : Nat) (phase : Bool) (es : Rows) : Option Bool :=
  solveResidual cap (Orientation.reduced n phase es)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases supported : Orientation.recognized s = true
  · have out : Orientation.merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,supported,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (known : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) out).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp supported)).symm
  · simp [attempt,supported] at hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt cap (TwoEdgePaths.image f)).orElse fun _ => ThreeBitBranch.tryCNF cap f

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f))
    (fun _ => ThreeBitBranch.tryCNF_exact) hit

#print axioms pick_progress
#print axioms iter_bound
#print axioms run_exact
#print axioms run_fixed
#print axioms solveResidual_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch
