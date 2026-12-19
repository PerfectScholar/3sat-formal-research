import ResidualCyclicWindowAffineCutStream

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names mem_local)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open Pair (Axes Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 15500

abbrev Layer := Pair.Table Pair.Replies
abbrev BoundsTable := Pair.Menu × Pair.Menu
abbrev Cursor := (Names × Axes) × BoundsTable

def replies (cap : Nat) (s : State) (past g : Names) (src dst : Axes) : Layer :=
  Pair.tabulate fun x => Pair.tabulate fun y =>
    Component.solvePieces cap (transitionQuery s past g src dst x y)

def move (menu : Pair.Menu) (layer : Layer) (accept : Option Bool → Bool) : Pair.Menu :=
  Pair.tabulate fun y =>
    Pair.words.any fun x => Pair.read menu x && accept (Pair.read (Pair.read layer x) y)

def advance (m : BoundsTable) (layer : Layer) : BoundsTable :=
  (move m.1 layer (· == some true),move m.2 layer (· != some false))

def stage (cap : Nat) (s : State) (c : Cursor) (g : Names) : Option Cursor :=
  let past := c.1.1
  let next := past ++ g
  (axes s.1 next).map fun dst =>
    ((next,dst),advance c.2 (replies cap s past g c.1.2 dst))

def step (cap : Nat) (s : State) (c : Option Cursor) (g : Names) : Option Cursor :=
  c.bind fun state => stage cap s state g

def runOn (cap : Nat) (s : State) (gs : List Names) : Option Cursor :=
  (axes s.1 []).bind fun src =>
    gs.foldl (step cap s) (some (([],src),(Pair.init,Pair.init)))

def run (cap : Nat) (s : State) : Option Cursor :=
  runOn cap s (Marginal.layout s)

def finish (c : Cursor) : Option Bool :=
  if Pair.words.any (Pair.read c.2.1) then some true
  else if Pair.words.any (Pair.read c.2.2) then none else some false

def rejects (s : State) : Bool := s.2.any List.isEmpty || !XORSAT.solve s.1

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  if rejects s then some false else (run cap s).bind finish

private theorem seen (w : Word) : w ∈ Pair.words := by
  rcases w with ⟨_|_,_|_⟩ <;> decide

theorem move_exact (m : Pair.Menu) (layer : Layer) (accept : Option Bool → Bool) (y : Word) :
    Pair.read (move m layer accept) y = true ↔
      ∃ x, Pair.read m x = true ∧ accept (Pair.read (Pair.read layer x) y) = true := by
  simp only [move,Pair.read_tabulate,List.any_eq_true,Bool.and_eq_true]
  exact ⟨fun ⟨x,_,p,q⟩ => ⟨x,p,q⟩,fun ⟨x,p,q⟩ => ⟨x,seen x,p,q⟩⟩

def Bounds (s : State) (f : CNF Nat) (past : Names) (src : Axes) (m : BoundsTable) : Prop :=
  ∀ w, (Pair.read m.1 w = true → Prefix s f past src w) ∧
    (Prefix s f past src w → Pair.read m.2 w = true)

attribute [local irreducible] replies move Component.solvePieces transitionQuery axes in
theorem advance_bounds {cap : Nat} {s : State} {f : CNF Nat} {past g : Names}
    {src dst : Axes} {m : BoundsTable}
    (width : ∀ r ∈ s.2,r.length ≤ 2)
    (srcBuilt : axes s.1 past = some src) (dstBuilt : axes s.1 (past ++ g) = some dst)
    (prefixLocal : LocalOn f past) (currentLocal : LocalOn (TwoTerminal.localRows s.2 g) g)
    (disjoint : ∀ v ∈ g,v ∉ past) (old : Bounds s f past src m) :
    Bounds s (f ++ TwoTerminal.localRows s.2 g) (past ++ g) dst (advance m (replies cap s past g src dst)) := by
  have judge x y {b : Bool} (hit : Pair.read (Pair.read (replies cap s past g src dst) x) y = some b) :
      b = true ↔ Transition s past g src dst x y :=
    (Component.solvePieces_exact (q := transitionQuery s past g src dst x y)
      (fun r hr => by
        unfold transitionQuery at hr
        exact width r (mem_local.mp hr).1)
      (by simpa only [replies,Pair.read_tabulate] using hit)).trans
      (transition_exact s past g src dst x y currentLocal)
  intro y
  have exactness := prefix_step srcBuilt dstBuilt prefixLocal currentLocal disjoint y
  constructor
  · intro ready
    obtain ⟨x,prev,edge⟩ := (move_exact m.1 (replies cap s past g src dst) (· == some true) y).mp ready
    have accepted : Pair.read (Pair.read (replies cap s past g src dst) x) y = some true :=
      beq_iff_eq.mp edge
    exact exactness.mpr ⟨x,(old x).1 prev,(judge x y accepted).mp rfl⟩
  · intro goal
    obtain ⟨x,prev,edge⟩ := exactness.mp goal
    apply (move_exact m.2 (replies cap s past g src dst) (· != some false) y).mpr
    refine ⟨x,(old x).2 prev,?_⟩
    apply bne_iff_ne.mpr
    intro denied
    exact Bool.false_ne_true ((judge x y denied).mpr edge)

def suffixBody (s : State) (gs : List Names) : CNF Nat :=
  gs.flatMap (TwoTerminal.localRows s.2)

def Apart (a b : Names) : Prop := ∀ v ∈ b, v ∉ a

theorem layout_local {s : State} {g : Names} (chosen : g ∈ Marginal.layout s) :
    LocalOn (TwoTerminal.localRows s.2 g) g := by
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  obtain ⟨source,w,hw,atGroup⟩ := mem_local.mp hr
  have here : r ∈ TwoTerminal.localRows (Marginal.ambient s) g :=
    mem_local.mpr ⟨List.mem_append_left _ source,w,hw,atGroup⟩
  have component : g ∈ ClosedComponentSqueeze.components (Marginal.ambient s) := by
    simpa [Marginal.layout,Joint.groups,Joint.scaffold] using chosen
  exact ClosedComponentSqueeze.components_closed component here lit

theorem layout_apart (s : State) : (Marginal.layout s).Pairwise Apart := by
  let q : State := ([],Marginal.ambient s)
  change (Joint.groups q).Pairwise Apart
  have diff : (Joint.groups q).Pairwise (· ≠ ·) := Bridge.groups_nodup q
  apply diff.imp_of_mem
  intro a b ha hb ne v inB inA
  exact ne (Bridge.groups_overlap ha hb inA inB)

theorem body_of_layout (s : State) (nonempty : [] ∉ s.2) (a : Nat → Bool) :
    (suffixBody s (Marginal.layout s)).eval a = s.2.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro full r hr
    cases r with
    | nil => exact (nonempty hr).elim
    | cons l ls =>
      let q : State := ([],Marginal.ambient s)
      have rowSeen : l :: ls ∈ Joint.scaffold q := by
        have inAmbient : l :: ls ∈ Marginal.ambient s := List.mem_append_left _ hr
        simpa [q,Joint.scaffold] using inAmbient
      have active : l.1 ∈ (Joint.scaffold q).vars :=
        CNF.mem_vars.mpr ⟨_,rowSeen,l.2,List.mem_cons_self⟩
      obtain ⟨g,hg,inside⟩ := Joint.groups_cover q active
      exact full _ (List.mem_flatMap.mpr ⟨g,hg,mem_local.mpr ⟨hr,l,List.mem_cons_self,inside⟩⟩)
  · intro full r hr
    obtain ⟨g,_,used⟩ := List.mem_flatMap.mp hr
    exact full r (mem_local.mp used).1

theorem fold_none (cap : Nat) (s : State) (gs : List Names) :
    gs.foldl (step cap s) none = none := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ih

theorem fold_bounds {cap : Nat} {s : State} {gs : List Names} {f : CNF Nat}
    {past : Names} {src : Axes} {m : BoundsTable} {out : Cursor}
    (width : ∀ r ∈ s.2,r.length ≤ 2)
    (built : axes s.1 past = some src) (old : Bounds s f past src m)
    (localPast : LocalOn f past) (located : ∀ g ∈ gs, LocalOn (TwoTerminal.localRows s.2 g) g)
    (apartPast : ∀ g ∈ gs,Apart past g) (apart : gs.Pairwise Apart)
    (reached : gs.foldl (step cap s) (some ((past,src),m)) = some out) :
    Bounds s (f ++ suffixBody s gs) out.1.1 out.1.2 out.2 := by
  induction gs generalizing f past src m with
  | nil =>
    cases reached
    simpa [suffixBody] using old
  | cons g gs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp apart
    have here := located g List.mem_cons_self
    have sep := apartPast g List.mem_cons_self
    cases find : axes s.1 (past ++ g) with
    | none =>
      have dead : step cap s (some ((past,src),m)) g = none := by simp [step,stage,find]
      rw [List.foldl_cons,dead,fold_none] at reached
      contradiction
    | some dst =>
      have newBound := advance_bounds (cap := cap) width built find localPast here sep old
      have newLocal : LocalOn (f ++ TwoTerminal.localRows s.2 g) (past ++ g) := by
        intro v hv
        obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
        rcases List.mem_append.mp hr with before | now
        · exact List.mem_append_left _ (localPast (CNF.mem_vars.mpr ⟨r,before,b,hl⟩))
        · exact List.mem_append_right _ (here (CNF.mem_vars.mpr ⟨r,now,b,hl⟩))
      have nextSep (h : Names) (hh : h ∈ gs) : Apart (past ++ g) h := by
        intro v hv use
        rcases List.mem_append.mp use with oldP | newP
        · exact apartPast h (List.mem_cons_of_mem _ hh) v hv oldP
        · exact first h hh v hv newP
      have pass : gs.foldl (step cap s)
          (some (((past ++ g),dst),advance m (replies cap s past g src dst))) = some out := by
        simpa only [List.foldl_cons,step,Option.bind_some,stage,find,Option.map_some] using reached
      have rest := ih find newBound newLocal (fun h hh => located h (List.mem_cons_of_mem _ hh))
        nextSep tail pass
      simpa only [suffixBody,List.flatMap_cons,List.append_assoc] using rest

theorem runOn_invariant {cap : Nat} {s : State} {gs : List Names} {out : Cursor}
    (live : XORSAT.Satisfiable s.1) (width : ∀ r ∈ s.2,r.length ≤ 2)
    (located : ∀ g ∈ gs, LocalOn (TwoTerminal.localRows s.2 g) g)
    (separated : gs.Pairwise Apart) (hit : runOn cap s gs = some out) :
    Bounds s (suffixBody s gs) out.1.1 out.1.2 out.2 := by
  cases first : axes s.1 [] with
  | none => simp [runOn,first] at hit
  | some p =>
    have initial : Bounds s [] [] p (Pair.init,Pair.init) := by
      intro w
      have base (a : Nat → Bool) : signature [] p a = Pair.zeroWord := by
        have empty (e : AffineRows.Eqn) : mask e [] = [] := by
          unfold mask
          induction e.vars with
          | nil => rfl
          | cons v vs ih => simpa only [List.filter_cons,List.contains_nil,Bool.false_eq_true,ite_false] using ih
        simp [signature,empty,parity,Pair.zeroWord,Bool.zero_eq_false]
      constructor
      · intro chosen
        have yes : w = Pair.zeroWord := by simpa [Pair.init] using chosen
        obtain ⟨a,good⟩ := live
        exact ⟨a,good,rfl,(base a).trans yes.symm⟩
      · rintro ⟨a,_,_,hw⟩
        simp [Pair.init,hw.symm.trans (base a)]
    have pass : gs.foldl (step cap s) (some (([],p),(Pair.init,Pair.init))) =
        some out := by simpa only [runOn,first,Option.bind_some] using hit
    have checks := fold_bounds width first initial (by intro v hv; cases hv)
      located (by simp [Apart]) separated pass
    simpa using checks

theorem runOn_bounds {cap : Nat} {s : State} {gs : List Names} {out : Cursor}
    (live : XORSAT.Satisfiable s.1) (width : ∀ r ∈ s.2,r.length ≤ 2)
    (perm : gs.Perm (Marginal.layout s)) (hit : runOn cap s gs = some out) :
    Bounds s (suffixBody s gs) out.1.1 out.1.2 out.2 := by
  have swap {a b : Names} (h : Apart a b) : Apart b a := fun v hv hb => h v hb hv
  exact runOn_invariant live width
    (fun g hg => layout_local (g := g) (perm.mem_iff.mp hg))
    ((perm.pairwise_iff swap).mpr (layout_apart s)) hit

theorem run_bounds {cap : Nat} {s : State} {out : Cursor} (live : XORSAT.Satisfiable s.1)
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : run cap s = some out) :
    Bounds s (suffixBody s (Marginal.layout s)) out.1.1 out.1.2 out.2 :=
  runOn_bounds live width (List.Perm.refl _) hit

theorem finish_exact {s : State} {f : CNF Nat} {out : Cursor} {b : Bool}
    (bounds : Bounds s f out.1.1 out.1.2 out.2) (hit : finish out = some b) :
    b = true ↔ Satisfiable (s.1,f) := by
  by_cases low : Pair.words.any (Pair.read out.2.1) = true
  · have bval : true = b := by simpa [finish,low] using hit
    subst b
    obtain ⟨w,_,good⟩ := List.any_eq_true.mp low
    obtain ⟨a,source,body,_⟩ := (bounds w).1 good
    exact iff_of_true rfl ⟨a,source,body⟩
  · by_cases high : Pair.words.any (Pair.read out.2.2) = true
    · simp [finish,low,high] at hit
    · have bval : false = b := by simpa [finish,low,high] using hit
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,source,body⟩
      let w := signature out.1.1 out.1.2 a
      exact high (List.any_eq_true.mpr ⟨w,seen w,(bounds w).2 ⟨a,source,body,rfl⟩⟩)

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases rejected : rejects s = true
  · have bit : false = b := by simpa [solveResidual,rejected] using hit
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,valid,body⟩
    have accepted : XORSAT.solve s.1 = true := (XORSAT.solve_eq_true_iff _).mpr ⟨a,valid⟩
    have empty : s.2.any List.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro any
      obtain ⟨r,hr,isEmpty⟩ := List.any_eq_true.mp any
      have law := (CNF.eval_eq_true_iff ..).mp body r hr
      have nil : r = [] := List.isEmpty_iff.mp isEmpty
      subst r
      cases law
    simp [rejects,empty,accepted] at rejected
  · have gate : s.2.any List.isEmpty = false ∧ XORSAT.solve s.1 = true := by
      cases h : s.2.any List.isEmpty <;> cases x : XORSAT.solve s.1 <;>
        simp_all [rejects]
    have nonempty : [] ∉ s.2 := fun h => Bool.false_ne_true
      (gate.1.symm.trans (List.any_eq_true.mpr ⟨[],h,rfl⟩))
    cases ran : run cap s with
    | none => simp [solveResidual,rejected,ran] at hit
    | some out =>
      have done : finish out = some b := by simpa [solveResidual,rejected,ran] using hit
      have theoremDone := finish_exact (run_bounds ((XORSAT.solve_eq_true_iff _).mp gate.2) width ran) done
      refine theoremDone.trans (exists_congr fun a => ?_)
      simp only [body_of_layout s nonempty a]


def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,yes,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := reduced (Boundary.header s) t s.1) (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (out : merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]
    exact (joined (each false) (each true) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => Marginal.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Marginal.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms move_exact
#print axioms advance_bounds
#print axioms layout_apart
#print axioms body_of_layout
#print axioms fold_bounds
#print axioms runOn_invariant
#print axioms runOn_bounds
#print axioms run_bounds
#print axioms finish_exact
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream
