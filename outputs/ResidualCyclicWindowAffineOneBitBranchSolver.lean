import ResidualCyclicWindowAffineOneBitBranch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names localRows mem_local)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3000000
set_option maxRecDepth 17000

abbrev Summary := Eqn × (Rows × Rows)
abbrev Book := List (Names × Option Summary)

def summary (cap : Nat) (s : State) (g : Names) : Option Summary :=
  (one s.1 g).map fun e =>
    let x := Component.solvePieces cap (blockQuery s g [pin g e false])
    let y := Component.solvePieces cap (blockQuery s g [pin g e true])
    (e,restrictions g e (x == some true) (y == some true),
       restrictions g e (x != some false) (y != some false))

def book (cap : Nat) (s : State) : Book :=
  (Marginal.layout s).map fun g => (g,summary cap s g)

def chooseCenter (items : Book) : Option Names :=
  ((items.find? (fun item => item.2.isNone)).orElse fun _ => items.head?).map Prod.fst

def withoutCenter (items : Book) (g : Names) : Book := items.filter fun item => item.1 != g

def rowsFor (upper : Bool) (item : Option Summary) : Rows :=
  item.elim [] fun data => if upper then data.2.2 else data.2.1

def extra (upper : Bool) (items : Book) : Rows := items.flatMap fun item => rowsFor upper item.2

def verdict (lo hi : Option Bool) : Option Bool :=
  if lo == some true then some true else if hi == some false then some false else none

def runCenter (cap : Nat) (s : State) (g : Names) (items : Book) : Option Bool :=
  if items.all (fun item => item.2.isSome) then
    verdict (Component.solvePieces cap (blockQuery s g (extra false items)))
      (Component.solvePieces cap (blockQuery s g (extra true items)))
  else none

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  if CutStream.rejects s then some false
  else
    let items := book cap s
    (chooseCenter items).bind fun center => runCenter cap s center (withoutCenter items center)

private theorem chooseCenter_mem {items : Book} {g : Names} (chosen : chooseCenter items = some g) :
    ∃ d, (g,d) ∈ items := by
  obtain ⟨⟨u,d⟩,select,eq⟩ := Option.map_eq_some_iff.mp chosen
  change u = g at eq
  subst g
  refine ⟨d,?_⟩
  cases h : items.find? (fun item => item.2.isNone) with
  | none =>
    have selected : items.head? = some (u,d) := by simpa only [h,Option.orElse_none] using select
    cases items with
    | nil => cases selected
    | cons x xs =>
      have eq : x = (u,d) := Option.some.inj selected
      exact eq ▸ List.mem_cons_self
  | some item =>
    have eq : item = (u,d) := by simpa only [h,Option.orElse_some,Option.some.injEq] using select
    exact eq ▸ List.mem_of_find?_eq_some h

theorem book_center_mem {cap : Nat} {s : State} {g : Names} (ready : chooseCenter (book cap s) = some g) :
    g ∈ Marginal.layout s := by
  obtain ⟨d,hd⟩ := chooseCenter_mem ready
  obtain ⟨h,hh,equal⟩ := List.mem_map.mp hd
  have eq : h = g := congrArg Prod.fst equal
  exact eq ▸ hh

theorem summary_bounds {cap : Nat} {s : State} {g : Names} {z : Summary}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (belongs : g ∈ Marginal.layout s) (ready : summary cap s g = some z) :
    one s.1 g = some z.1 ∧
      ∀ a, (z.2.1.Holds a → LeafFeasible s g z.1 (bitAt g z.1 a)) ∧
        (LeafFeasible s g z.1 (bitAt g z.1 a) → z.2.2.Holds a) := by
  cases pick : one s.1 g with
  | none => simp [summary,pick] at ready
  | some e =>
    have check (b : Bool) {t : Bool}
        (out : Component.solvePieces cap (blockQuery s g [pin g e b]) = some t) :
        t = true ↔ LeafFeasible s g e b :=
      (Component.solvePieces_exact (q := blockQuery s g [pin g e b])
        (fun r hr => width r (mem_local.mp hr).1) out).trans
        (leafQuery_exact s e b (CutStream.layout_local belongs))
    have shape : z = (e,
        restrictions g e
          (Component.solvePieces cap (blockQuery s g [pin g e false]) == some true)
          (Component.solvePieces cap (blockQuery s g [pin g e true]) == some true),
        restrictions g e
          (Component.solvePieces cap (blockQuery s g [pin g e false]) != some false)
          (Component.solvePieces cap (blockQuery s g [pin g e true]) != some false)) := by
      simpa only [summary,pick,Option.map_some,Option.some.injEq] using ready.symm
    subst z
    refine ⟨rfl,?_⟩
    intro a
    simp only [restrictions_exact]
    cases atBit : bitAt g e a
    all_goals
      simp only [Bool.false_eq_true,ite_false,ite_true]
      exact ⟨fun okay => (check _ (beq_iff_eq.mp okay)).mp rfl,fun h =>
        bne_iff_ne.mpr (fun no => Bool.false_ne_true ((check _ no).mpr h))⟩

private theorem body_ordered {s : State} {gs : List Names}
    (ordered : gs.Perm (Marginal.layout s)) (nonempty : [] ∉ s.2) (a : Nat → Bool) :
    (CutStream.suffixBody s gs).eval a = s.2.eval a := by
  rw [← CutStream.body_of_layout s nonempty a]
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  have same (r : Clause Nat) :
      r ∈ CutStream.suffixBody s gs ↔ r ∈ CutStream.suffixBody s (Marginal.layout s) := by
    simp only [CutStream.suffixBody,List.mem_flatMap,ordered.mem_iff]
  simp only [same]

theorem runCenter_exact {cap : Nat} {s : State} {center : Names} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (noEmpty : [] ∉ s.2) (used : center ∈ Marginal.layout s)
    (hit : runCenter cap s center (withoutCenter (book cap s) center) = some b) :
    b = true ↔ Satisfiable s := by
  let gs := (Marginal.layout s).filter (· != center)
  let items := gs.map fun g => (g,summary cap s g)
  have reshape : withoutCenter (book cap s) center = items := by
    simp [withoutCenter,book,items,gs,List.filter_map,Function.comp_def]
  rw [reshape] at hit
  by_cases ready : items.all (fun item => item.2.isSome) = true
  · let data (g : Names) := (summary cap s g).getD (Pair.pad,[],[])
    let refs := gs.map fun g => (g,(data g).1)
    have stated (g : Names) (hg : g ∈ gs) : summary cap s g = some (data g) := by
      have yes := List.all_eq_true.mp ready _ (List.mem_map_of_mem (f := fun g => (g,summary cap s g)) hg)
      cases e : summary cap s g <;> simp_all [data]
    have found (g : Names) (hg : g ∈ gs) : g ∈ Marginal.layout s := (List.mem_filter.mp hg).1
    have props (g : Names) (hg : g ∈ gs) :=
      summary_bounds width (found g hg) (stated g hg)
    have shape (upper : Bool) (a : Nat → Bool) : (extra upper items).Holds a ↔
        ∀ g ∈ gs, (if upper then (data g).2.2 else (data g).2.1).Holds a := by
      constructor
      · intro all g hg e he
        apply all e
        apply List.mem_flatMap.mpr
        refine ⟨(g,summary cap s g),List.mem_map_of_mem hg,?_⟩
        simpa only [rowsFor,stated g hg,Option.elim_some] using he
      · intro all e he
        obtain ⟨item,hi,inRows⟩ := List.mem_flatMap.mp he
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
        exact all g hg e (by simpa only [rowsFor,stated g hg,Option.elim_some] using inRows)
    have nodup : (Marginal.layout s).Nodup := Bridge.groups_nodup ([],Marginal.ambient s)
    have order : (center :: gs).Perm (Marginal.layout s) := by
      simpa only [gs,← nodup.erase_eq_filter center] using (List.perm_cons_erase used).symm
    have swap {a c : Names} (h : CutStream.Apart a c) : CutStream.Apart c a :=
      fun v hv hc => h v hc hv
    have separate := List.pairwise_cons.mp ((order.pairwise_iff swap).mpr (CutStream.layout_apart s))
    have localCenter := CutStream.layout_local (s := s) used
    have response (upper : Bool) {t : Bool}
        (out : Component.solvePieces cap (blockQuery s center (extra upper items)) = some t) :
        t = true ↔ Satisfiable (s.1 ++ extra upper items,TwoTerminal.localRows s.2 center) :=
      (Component.solvePieces_exact (q := blockQuery s center (extra upper items))
        (fun r hr => width r (mem_local.mp hr).1) out).trans (blockQuery_exact s _ localCenter)
    let low := Component.solvePieces cap (blockQuery s center (extra false items))
    let high := Component.solvePieces cap (blockQuery s center (extra true items))
    have out : verdict low high = some b := by simpa only [runCenter,ready,ite_true] using hit
    by_cases yes : low = some true
    · have value : true = b := by simpa [verdict,yes] using out
      subst b
      obtain ⟨a,board,root⟩ := (response false yes).mp rfl
      have ⟨source,limits⟩ := (holds_append ..).mp board
      have joins (l : Leaf) (hl : l ∈ refs) : l.1 ∈ gs ∧ l.2 = (data l.1).1 := by
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
        exact ⟨hg,rfl⟩
      have axes (l : Leaf) (hl : l ∈ refs) : one s.1 l.1 = some l.2 :=
        (joins l hl).2.symm ▸ (props l.1 (joins l hl).1).1
      have localScope (l : Leaf) (hl : l ∈ refs) :=
        CutStream.layout_local (s := s) (found l.1 (joins l hl).1)
      have sepLeaves : refs.Pairwise (fun r t => CutStream.Apart r.1 t.1) :=
        List.pairwise_map.mpr separate.2
      have apartRoot (l : Leaf) (hl : l ∈ refs) := swap (separate.1 l.1 (joins l hl).1)
      have correct (l : Leaf) (hl : l ∈ refs) : LeafBound s l a := by
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
        exact ((props g hg).2 a).1 ((shape false a).mp limits g hg)
      obtain ⟨w,hw,leaves,centerSame⟩ := glue_leaves s refs center source axes localScope sepLeaves apartRoot correct
      have holdsCenter : (TwoTerminal.localRows s.2 center).eval w = true :=
        (CNF.eval_congr (fun v hv => centerSame v (localCenter hv))).trans root
      have holdsOthers : (CutStream.suffixBody s gs).eval w = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨g,hg,atRow⟩ := List.mem_flatMap.mp hr
        exact (CNF.eval_eq_true_iff ..).mp (leaves _ (List.mem_map_of_mem hg)) r atRow
      have all := body_ordered order noEmpty w
      have eval : s.2.eval w = true := all.symm.trans (by
        change (TwoTerminal.localRows s.2 center ++ CutStream.suffixBody s gs).eval w = true
        simp [CNF.eval_append,holdsCenter,holdsOthers])
      exact iff_of_true rfl ⟨w,hw,eval⟩
    · by_cases denied : high = some false
      · have value : false = b := by simpa [verdict,yes,denied] using out
        subst b
        refine iff_of_false Bool.false_ne_true ?_
        rintro ⟨a,source,body⟩
        have localEval (g : Names) : (TwoTerminal.localRows s.2 g).eval a = true :=
          (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp body r (mem_local.mp hr).1)
        have extraOK := (shape true a).mpr fun g hg =>
          ((props g hg).2 a).2 ⟨a,source,localEval g,rfl⟩
        exact Bool.false_ne_true ((response true denied).mpr
          ⟨a,(holds_append ..).mpr ⟨source,extraOK⟩,localEval center⟩)
      · simp [verdict,yes,denied] at out
  · simp [runCenter,ready] at hit

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases reject : CutStream.rejects s = true
  · exact CutStream.solveResidual_exact (cap := cap) width (by
      simpa only [solveResidual,CutStream.solveResidual,reject,ite_true] using hit)
  · have noEmpty : [] ∉ s.2 := by
      intro empty
      have bad : s.2.any List.isEmpty = true := List.any_eq_true.mpr ⟨[],empty,rfl⟩
      simp [CutStream.rejects,bad] at reject
    cases center : chooseCenter (book cap s) with
    | none => simp [solveResidual,reject,center] at hit
    | some g =>
      exact runCenter_exact width noEmpty (book_center_mem center)
        (by simpa only [solveResidual,ite_eq_right reject,center,Option.bind_some] using hit)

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
  (attempt cap s).orElse fun _ => Seam.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Seam.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms summary_bounds
#print axioms runCenter_exact
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch
