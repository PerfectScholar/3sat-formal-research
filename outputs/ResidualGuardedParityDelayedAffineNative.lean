import ResidualGuardedParityDelayedAffine
import ResidualGuardedParityDelayedNative
import ResidualPhaseAffineProjectionNative
import Mathlib.Data.List.Perm.Subperm

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine

set_option maxHeartbeats 1600000

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn encNames)
open AffineClauseLearning (pin)

private abbrev encState := encPair encBool encBool
private abbrev encJoint := encPair encState encState
private abbrev encPiece := encPair encJoint encSystem
private abbrev encPieces := encList encPiece
private abbrev encEvent := encPair encBool (encPair encNat (encPair encBool (encPair encBool encBool)))
private abbrev encPairStage := encPair encStage encPiece

private theorem forget_poly : ComputableInPolyTime forget encStage encNames := by
  let rest := snd encEvent (encPair encNames encNames)
  let name := (fst encEvent (encPair encNames encNames)).snd'.fst'
  let ctx := fst encStage encNat
  let test := bool_not.comp (contains (rest.snd'.comp ctx) (snd encStage encNat))
  exact filterWithInput (cons' name rest.fst') test

private theorem state_poly (b : Bool) :
    ComputableInPolyTime (fun p : Stage × Piece => step p.1.1 p.2.1 b) encPairStage encJoint :=
  Delayed.step_poly.comp (((fst encStage encPiece).fst'.prod (snd encStage encPiece).fst').prod (const b))

private theorem plain_poly : ComputableInPolyTime (fun p : Stage × Piece => plain p.1 p.2)
    encPairStage encPiece :=
  (state_poly false).prod (AffineRows.project_poly.comp
    ((snd encStage encPiece).snd'.prod (forget_poly.comp (fst encStage encPiece))))

private theorem pinned_poly (b : Bool) :
    ComputableInPolyTime (fun p : Stage × Piece => pinned p.1 p.2 b) encPairStage encPiece := by
  let t := fst encStage encPiece
  let name := t.fst'.snd'.fst'
  have names := cons' name (const ([] : List Nat))
  have row := encAffineEquation_mk_polyTime encNat names (const b)
  have input := cons' row (snd encStage encPiece).snd'
  exact (state_poly b).prod (AffineRows.project_poly.comp (input.prod (forget_poly.comp t)))

private theorem split_poly :
    ComputableInPolyTime (fun p : Stage × Piece => split p.1 p.2) encPairStage encPieces := by
  let empty := const ([] : List Piece) (encIn := encPairStage) (encOut := encPieces)
  exact ite_decide (decide_eq' (state_poly false) (state_poly true)) (cons' plain_poly empty)
    (cons' (pinned_poly false) (cons' (pinned_poly true) empty))

theorem advance_poly :
    ComputableInPolyTime (fun p : List Piece × Stage => advance p.2 p.1)
      (encPair encPieces encStage) encPieces := by
  let arg := encPair encPieces encStage
  have each := split_poly.comp ((fst arg encPiece).snd'.prod (snd arg encPiece))
  have all := flatMapWithInput (f := fun (p : List Piece × Stage) x => split p.2 x) (fst encPieces encStage) each
  have live := XORSAT.computableInPolyTime_solve.comp (snd arg encPiece).snd'
  exact filterWithInput all live

def clip (cap : Nat) (base : List Piece) (p : Stage) : Option (List Piece) :=
  let next := advance p base
  if next.length ≤ cap then some next else none

def carry (cap : Nat) (base : Option (List Piece)) (p : Stage) : Option (List Piece) :=
  base.bind fun ps => clip cap ps p

private abbrev encClip := encPair (encPair encUnary (encOption encPieces)) encStage

private theorem carry_poly :
    ComputableInPolyTime (fun p : (Nat × Option (List Piece)) × Stage => carry p.1.1 p.1.2 p.2)
      encClip (encOption encPieces) := by
  let parent := fst encClip encPieces
  let stage := parent.snd'
  let cap := parent.fst'.fst'
  have next := advance_poly.comp ((snd encClip encPieces).prod stage)
  have size := unary_le' ((length_list encPiece).comp next) cap
  have body := ite_decide size ((optionSome encPieces).comp next) (const none)
  have m := optionElimWithInput (body := fun (p : (Nat × Option (List Piece)) × Stage) ps => clip p.1.1 ps p.2)
    (fst (encPair encUnary (encOption encPieces)) encStage).snd' (const none) body
  exact m.of_enc_eq (fun p => by unfold carry; cases p.1.2 <;> rfl)

private def catalogue (ps : List Stage) : List Nat := ps.map fun p => p.1.2.1

private theorem catalogue_poly : ComputableInPolyTime catalogue encStages encNames :=
  map ((fst encEvent (encPair encNames encNames)).snd'.fst')

private theorem perm_length {xs ys : List Nat} (eq : xs.Perm ys) :
    (encNames xs).length = (encNames ys).length := by
  induction eq with
  | nil => rfl
  | cons x _ ih =>
    simp only [encNames,encList_cons,List.length_append,length_frame] at ih ⊢
    rw [ih]
  | swap x y xs =>
    simp only [encNames,encList_cons,List.length_append,length_frame]
    omega
  | trans a b ihA ihB => exact ihA.trans ihB

private theorem vars_length {xs ys : List Nat} (nodup : xs.Nodup) (sub : xs ⊆ ys) :
    (encNames xs).length ≤ (encNames ys).length := by
  obtain ⟨zs,eq,sub⟩ := nodup.subperm sub
  have h := length_encList_sublist encNat sub
  rw [perm_length eq] at h
  exact h

private theorem equations_length (ns : List Nat) (F : Equations)
    (layout : ∀ e ∈ F, e.vars.Nodup ∧ e.vars ⊆ ns) :
    (encSystem F).length ≤ F.length * (4*(encNames ns).length+5) := by
  induction F with
  | nil => simp [encSystem,XORSAT.encoding,encList_nil]
  | cons e rest ih =>
    obtain ⟨nd,scope⟩ := layout e List.mem_cons_self
    have each := vars_length nd scope
    have tail := ih (fun r hr => layout r (List.mem_cons_of_mem _ hr))
    change (encList encNat e.vars).length ≤ (encNames ns).length at each
    change (encList encEqn (e::rest)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,encAffineEquation_apply,length_encPair]
    simp only [encBool_apply,List.length_nil,List.length_cons]
    rw [Nat.succ_mul rest.length (4*(encNames ns).length+5)]
    change (encList encEqn rest).length ≤ _ at tail
    omega

private theorem pieces_length (ns : List Nat) (n : Nat) (ps : List Piece)
    (layout : ∀ z ∈ ps, Layout ns n z) :
    (encPieces ps).length ≤ ps.length * (128+2*(n*(4*(encNames ns).length+5))) := by
  induction ps with
  | nil => simp [encPieces,encList_nil]
  | cons s rest ih =>
    obtain ⟨num,used⟩ := layout s List.mem_cons_self
    have board := (equations_length ns s.2 used).trans (Nat.mul_le_mul_right _ num)
    have state (j : Joint) : (encJoint j).length ≤ 30 := by
      rcases j with ⟨⟨a,b⟩,⟨c,d⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    have headBound : (encPiece s).length ≤ 61+n*(4*(encNames ns).length+5) := by
      change (encPair encJoint encSystem s).length ≤ _
      rw [length_encPair]
      have size := state s.1
      omega
    have tail := ih (fun z hz => layout z (List.mem_cons_of_mem _ hz))
    simp only [encPieces,encList_cons,List.length_append,length_frame,List.length_cons] at tail ⊢
    rw [Nat.succ_mul rest.length (128+2*(n*(4*(encNames ns).length+5)))]
    omega

def runBounded (cap : Nat) (ps : List Stage) : Option (List Piece) :=
  ps.foldl (carry cap) (some [((start,start),[])])

theorem runWithBudget_poly :
    ComputableInPolyTime (fun p : Nat × List Stage => runBounded p.1 p.2)
      (encPair encUnary encStages) (encOption encPieces) := by
  let inv (input : Nat × List Stage) (used : List Stage) (next : Option (List Piece)) := ∀ ps,
    next = some ps → ps.length ≤ max 1 input.1 ∧ ∀ z ∈ ps, Layout (catalogue input.2) used.length z
  have init (input : Nat × List Stage) : inv input [] (some [((start,start),[])]) := by
    intro ps eq
    obtain rfl := Option.some.inj eq.symm
    refine ⟨le_max_left ..,?_⟩
    intro z h
    obtain rfl := List.mem_singleton.mp h
    simp [Layout]
  have growth (input : Nat × List Stage) (used : List Stage) (cur : Option (List Piece)) (p : Stage)
      (here : (used++[p]).IsPrefix input.2) (old : inv input used cur) :
      inv input (used++[p]) (carry input.1 cur p) := by
    intro xs hit
    cases h : cur with
    | none => simp [carry,h] at hit
    | some ps =>
      have previous := (old ps h).2
      have name : p.1.2.1 ∈ catalogue input.2 :=
        List.mem_map_of_mem (here.subset (List.mem_append_right _ List.mem_cons_self))
      by_cases fits : (advance p ps).length ≤ input.1
      · have eq : advance p ps = xs := Option.some.inj (by simpa [carry,h,clip,fits] using hit)
        subst xs
        exact ⟨fits.trans (le_max_right ..),by
          simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
            using advance_layout p ps _ _ name previous⟩
      · simp [carry,h,clip,fits] at hit
  let whole := encPair encUnary encStages
  let src := snd encUnary encStages
  let cost (input : Nat × List Stage) :=
    1+max 1 input.1 * (128+2*(input.2.length*(4*(encNames (catalogue input.2)).length+5)))
  have len : PolyBounded (fun p => (whole p).length) (fun p => p.2.length) := by
    simpa [whole,encUnary_apply] using ((length_list encStage).comp src).polyBounded_length
  have cap : PolyBounded (fun p => (whole p).length) (fun p => p.1) := by
    simpa [whole,encUnary_apply] using (fst encUnary encStages).polyBounded_length
  have capacity : PolyBounded (fun p => (whole p).length) (fun p => max 1 p.1) :=
    ((PolyBounded.const 1).add cap).mono fun p => by omega
  have nms := (catalogue_poly.comp src).polyBounded_length
  have costPoly : PolyBounded (fun p => (whole p).length) cost :=
    (PolyBounded.const 1).add (capacity.mul ((PolyBounded.const 128).add
      ((PolyBounded.const 2).mul (len.mul (((PolyBounded.const 4).mul nms).add (PolyBounded.const 5))))))
  have encoded (input : Nat × List Stage) (used : List Stage) (cur : Option (List Piece))
      (here : used.IsPrefix input.2) (old : inv input used cur) :
      ((encOption encPieces) cur).length ≤ cost input := by
    cases cur with
    | none => simp [cost]
    | some ps =>
      obtain ⟨size,layout⟩ := old ps rfl
      have bound := pieces_length (catalogue input.2) input.2.length ps (fun z hz =>
        ⟨(layout z hz).1.trans here.length_le,(layout z hz).2⟩)
      have all := bound.trans (Nat.mul_le_mul_right _ size)
      simp only [cost,encOption_some,List.length_cons]
      omega
  exact (foldlWith_spec (step := carry) (fst encUnary encStages) src
    (const (some ([((start,start),[])] : List Piece))) carry_poly inv init growth costPoly encoded).1

theorem runBounded_poly (cap : Nat) :
    ComputableInPolyTime (runBounded cap) encStages (encOption encPieces) :=
  runWithBudget_poly.comp ((const cap).prod id')

private theorem fold_none (cap : Nat) (ss : List Stage) : ss.foldl (carry cap) none = none := by
  induction ss with
  | nil => rfl
  | cons p rest ih => exact ih

theorem runBounded_exact {cap : Nat} {ss : List Stage} {out : List Piece}
    (hit : runBounded cap ss = some out) : out = reached ss := by
  have loop (ss : List Stage) (ps : List Piece)
      (hit : ss.foldl (carry cap) (some ps) = some out) :
      out = ss.foldl (fun q p => advance p q) ps := by
    induction ss generalizing ps with
    | nil => exact (Option.some.inj hit).symm
    | cons p tail ih =>
      by_cases fits : (advance p ps).length ≤ cap
      · exact ih (advance p ps) (by simpa [carry,clip,fits] using hit)
      · simp [carry,clip,fits,fold_none] at hit
  exact loop _ _ hit

theorem runBounded_complete {cap : Nat} {ss : List Stage}
    (fits : ∀ pre p tail, pre++p::tail = ss → (advance p (reached pre)).length ≤ cap) :
    runBounded cap ss = some (reached ss) := by
  induction ss using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre p ih =>
    have all (xs : List Stage) (x : Stage) (tail : List Stage) (h : xs++x::tail = pre) :
        (advance x (reached xs)).length ≤ cap :=
      fits xs x (tail++[p]) (by simpa only [List.cons_append,List.append_assoc] using congrArg (· ++ [p]) h)
    have last := fits pre p [] rfl
    simp only [runBounded,reached,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change carry cap (runBounded cap pre) p = some (advance p (reached pre))
    rw [ih all]
    simp [carry,clip,last]

def check (cap : Nat) (s : List Event) : Option Bool :=
  (runBounded cap (Delayed.annotate s)).map fun ps => ps.any (fun p => accepts p.1 && XORSAT.solve p.2)

theorem checkWithBudget_poly :
    ComputableInPolyTime (fun p : Nat × List Event => check p.1 p.2)
      (encPair encUnary Delayed.encSchedule) (encOption encBool) := by
  let ctx := encPair encPieces encPiece
  let piece := snd encPieces encPiece
  have yes := bool_and' piece.fst'.fst'.fst' piece.fst'.snd'.fst'
  have live := XORSAT.computableInPolyTime_solve.comp piece.snd'
  have decidePiece : ComputableInPolyTime (fun p : List Piece × Piece => accepts p.2.1 && XORSAT.solve p.2.2)
      ctx encBool := bool_and' yes live
  have scan := anyWithInput (test := fun (_ : List Piece) p => accepts p.1 && XORSAT.solve p.2)
    id' decidePiece
  let input := encPair encUnary Delayed.encSchedule
  have prepare := (fst encUnary Delayed.encSchedule).prod
    (Delayed.annotate_poly.comp (snd encUnary Delayed.encSchedule))
  exact optionMapWithInput (f := fun (_ : Nat × List Event) ps => ps.any (fun p => accepts p.1 && XORSAT.solve p.2))
    (runWithBudget_poly.comp prepare) (scan.comp (snd input encPieces))

theorem check_poly (cap : Nat) : ComputableInPolyTime (check cap) Delayed.encSchedule (encOption encBool) :=
  checkWithBudget_poly.comp ((const cap).prod id')

theorem check_exact {cap : Nat} {s : List Event} {b : Bool} (hit : check cap s = some b) :
    b = Delayed.solve s := by
  unfold check at hit
  cases formed : runBounded cap (Delayed.annotate s) with
  | none => simp [formed] at hit
  | some out =>
    have shape := runBounded_exact formed
    have eq := Option.some.inj (by simpa only [formed,Option.map_some] using hit)
    rw [shape,Delayed.annotate_eq] at eq
    exact eq.symm.trans (solve_exact s)

theorem check_complete {cap : Nat} {s : List Event}
    (fits : ∀ pre p tail, pre++p::tail = stages [] s → (advance p (reached pre)).length ≤ cap) :
    check cap s = some (Delayed.solve s) := by
  rw [check,Delayed.annotate_eq,runBounded_complete fits,Option.map_some,← solve_exact]
  rfl

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.advance_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.checkWithBudget_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.check_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.check_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Affine.check_complete
