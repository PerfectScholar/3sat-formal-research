import ResidualPhaseRelativeBorderPortChainMixedClosure

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

private def evenRows : List (List Bool) := [[false,false,false],[false,true,true],[true,false,true],[true,true,false]]
private def nonzeroEvenRows : List (List Bool) := [[false,true,true],[true,false,true],[true,true,false]]
private def equalRows : List (List Bool) := [[false,false,false],[false,true,true]]
private def fixedRow : List (List Bool) := [[false,true,true]]

private def constraint (names : List Nat) (rows : List (List Bool)) : Constraint Table Nat :=
  ⟨⟨names.length,rows⟩,names⟩

private def left (rows : List (List Bool)) : Constraint Table Nat := constraint [0,1,2] rows
private def right (rows : List (List Bool)) : Constraint Table Nat := constraint [3,1,2] rows
private def unit : Constraint Table Nat := constraint [3] [[false]]
private def either (rows : List (List Bool)) : Constraint Table Nat := constraint [0,4] rows
private def implication (rows : List (List Bool)) : Constraint Table Nat := constraint [4,1] rows
private def eitherRows : List (List Bool) := [[false,true],[true,false],[true,true]]
private def implicationRows : List (List Bool) := [[false,false],[false,true],[true,true]]

def relay : Tables := [left evenRows,right evenRows,unit,either eitherRows,implication implicationRows]
def firstBinary : Tables := [left nonzeroEvenRows,right equalRows,unit,either eitherRows,implication implicationRows]
def firstRound : Tables := [left fixedRow,right equalRows,unit,either [[false,true]],implication implicationRows]
def secondRound : Tables := [left fixedRow,right fixedRow,unit,either [[false,true]],implication [[true,true]]]
private def affineOnce : Tables := [left equalRows,right equalRows,unit,either [[false,true]],implication implicationRows]

private def inRange (f : Tables) : Prop := ∀ c∈f, ∀ v∈c.scope, v<5
private def agree (a b : Nat → Bool) : Prop := ∀ v<5, a v=b v

private def sample (w : List Bool) (v : Nat) : Bool := w.getD v false

private def enumerate (ok : (Nat → Bool) → Bool) (pins : Pins) : Bool :=
  (bitWords 5).any fun w =>
    ok (sample w) && pins.all (fun p => sample w p.1==p.2)

private theorem enumerate_exact (ok : (Nat → Bool) → Bool)
    (stable : ∀ a b, agree a b → ok a=ok b) (p : Pins) (names : ∀ l∈p, l.1<5) :
    enumerate ok p=true ↔ ∃ a : Nat → Bool, ok a=true ∧ ∀ l∈p, a l.1=l.2 := by
  constructor
  · intro yes
    obtain ⟨w,_,actually⟩ := List.any_eq_true.mp yes
    have ⟨holds,assigns⟩ := Bool.and_eq_true_iff.mp actually
    exact ⟨sample w,holds,fun l hl => beq_iff_eq.mp (List.all_eq_true.mp assigns l hl)⟩
  · rintro ⟨a,model,fixed⟩
    let saved := (List.range 5).map a
    have inside : saved∈bitWords 5 := (mem_bitWords ..).mpr (by simp [saved])
    have same : agree (sample saved) a := by
      intro v hv
      unfold sample
      rw [List.getD_eq_getElem _ _ (by simpa [saved] using hv)]
      simp [saved]
    refine List.any_eq_true.mpr ⟨saved,inside,Bool.and_eq_true_iff.mpr
      ⟨(stable _ _ same).trans model,List.all_eq_true.mpr ?_⟩⟩
    intro l hl
    exact beq_iff_eq.mpr ((same l.1 (names l hl)).trans (fixed l hl))

private theorem pin_names (c : Constraint Table Nat) (word : List Bool)
    (scope : ∀ v∈c.scope, v<5) : ∀ l∈c.scope.zip word, l.1<5 := by
  rintro ⟨v,b⟩ used
  exact scope _ (List.of_mem_zip used).1

private theorem shadow_names {f : Tables} (scope : inRange f) : ∀ v∈(ProjectedPins.shadow f).vars, v<5 := by
  intro v hv
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨c,hc,one⟩ := List.mem_flatMap.mp hr
  obtain ⟨i,hi,two⟩ := List.mem_flatMap.mp one
  obtain ⟨j,hj,inside⟩ := List.mem_flatMap.mp two
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp inside
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  rcases hb with h | h
  · exact h.1.symm ▸ scope c hc _ (List.fst_mem_of_mem_zipIdx hi)
  · exact h.1.symm ▸ scope c hc _ (List.fst_mem_of_mem_zipIdx hj)

private theorem enumerate_binary {f : Tables} (bounded : inRange f) {c : Constraint Table Nat}
    (hc : c∈f) (word : List Bool) :
    ProjectedPins.viable (ProjectedPins.shadow f) (c.scope.zip word)=
      enumerate (fun a => (ProjectedPins.shadow f).eval a) (c.scope.zip word) := by
  rw [Bool.eq_iff_iff,ProjectedPins.viable_exact (ProjectedPins.shadow_binary f),
    enumerate_exact _ (fun a b ok => CNF.eval_congr (fun v hv => ok v (shadow_names bounded v hv)))
      _ (pin_names c word (bounded c hc))]

private def affineEval (q : XORSAT.System) (a : Nat → Bool) : Bool :=
  q.all fun e => decide ((e.vars.map a).sum=e.rhs)

private theorem affineEval_exact (q : XORSAT.System) (a : Nat → Bool) :
    affineEval q a=true ↔ q.Holds a := by simp [affineEval,AffineSystem.Holds,AffineEquation.Holds,List.all_eq_true]

private theorem board_names {f : Tables} (scope : inRange f) :
    ∀ e∈AffineFrame.board f, ∀ v∈e.vars, v<5 := by
  intro e he v hv
  obtain ⟨c,hc,known⟩ := List.mem_flatMap.mp he
  obtain ⟨mask,_,rfl⟩ := List.mem_map.mp known
  exact scope c hc _ ((Support.retain_sublist _ _).subset hv)

private theorem enumerate_affine {f : Tables} (bounded : inRange f) {c : Constraint Table Nat}
    (hc : c∈f) (word : List Bool) :
    AffineFrame.viable (AffineFrame.board f) (c.scope.zip word)=
      enumerate (affineEval (AffineFrame.board f)) (c.scope.zip word) := by
  have stable (a b : Nat → Bool) (same : agree a b) :
      affineEval (AffineFrame.board f) a=affineEval (AffineFrame.board f) b := by
    rw [Bool.eq_iff_iff]
    simp only [affineEval,List.all_eq_true,decide_eq_true_eq]
    apply forall₂_congr
    intro e he
    have rows : e.vars.map a=e.vars.map b :=
      List.map_congr_left (fun v hv => same _ (board_names bounded e he v hv))
    simp [rows]
  rw [Bool.eq_iff_iff,AffineFrame.viable_exact,enumerate_exact _ stable _ (pin_names c word (bounded c hc))]
  simp only [affineEval_exact]

private def finiteBinary (f : Tables) : Tables :=
  f.map fun c => ⟨⟨c.rel.arity,c.rel.rows.filter (fun w =>
    enumerate (fun a => (ProjectedPins.shadow f).eval a) (c.scope.zip w))⟩,c.scope⟩

private def finiteAffine (f : Tables) : Tables :=
  f.map fun c => ⟨⟨c.rel.arity,c.rel.rows.filter (fun w =>
    enumerate (affineEval (AffineFrame.board f)) (c.scope.zip w))⟩,c.scope⟩

private theorem replay_binary {f : Tables} (bounded : inRange f) : byBinary f=finiteBinary f := by
  apply List.map_congr_left
  intro c hc
  have rows := List.filter_congr (l := c.rel.rows) (fun w _ => enumerate_binary bounded hc w)
  unfold BinaryInterface.trimTable BinaryInterface.trimRow
  rw [rows]

private theorem replay_affine {f : Tables} (bounded : inRange f) : byAffine f=finiteAffine f := by
  apply List.map_congr_left
  intro c hc
  have rows := List.filter_congr (l := c.rel.rows) (fun w _ => enumerate_affine bounded hc w)
  unfold AffineFrame.trimTable AffineFrame.keep
  rw [rows]

private theorem bounded (f : Tables) (which : f=relay ∨ f=firstBinary ∨ f=firstRound ∨ f=secondRound) :
    inRange f := by
  rcases which with rfl | rfl | rfl | rfl <;>
    simp [inRange,relay,firstBinary,firstRound,secondRound,left,right,unit,either,
      implication,constraint,List.mem_cons]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem first_binary : byBinary relay=firstBinary := by
  rw [replay_binary (bounded _ (by simp))]
  decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem first_step : step relay=firstRound := by
  unfold step
  rw [first_binary,replay_affine (bounded _ (by simp))]
  decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem second_binary : byBinary firstRound=secondRound := by
  rw [replay_binary (bounded _ (by simp))]
  decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem second_affine_fixed : byAffine secondRound=secondRound := by
  rw [replay_affine (bounded _ (by simp))]
  decide

theorem second_step : step firstRound=secondRound := by
  unfold step
  rw [second_binary,second_affine_fixed]

theorem two_rounds_are_needed : step relay≠relay ∧ step (step relay)≠step relay := by
  rw [first_step,second_step]
  decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem earlier_affine_declines : AffineFrame.direct relay=none := by
  have no : AffineFrame.ready relay=false := by decide
  have witness : relay.eval Table.sem (fun v => v==1 || v==2 || v==4)=true := by decide
  have good := (XORSAT.solve_eq_true_iff _).mpr ⟨_,AffineFrame.board_sound witness⟩
  have once : byAffine relay=affineOnce := by
    rw [replay_affine (bounded _ (by simp))]
    decide
  have left : (byAffine relay).Satisfiable Table.sem := by
    have formed : ∀ c∈relay, c.rel.wellFormed=true := by decide
    exact ⟨_,(AffineFrame.trim_exact formed _).mpr witness⟩
  obtain ⟨a,use⟩ := left
  have post := (XORSAT.solve_eq_true_iff _).mpr ⟨a,AffineFrame.board_sound use⟩
  have notDone : AffineFrame.ready affineOnce=false := by decide
  unfold AffineFrame.direct
  simp only [good,ite_true,no,Bool.false_eq_true,ite_false]
  change AffineFrame.screen (byAffine relay)=none
  have bad : AffineFrame.ready (byAffine relay)=false := by simpa only [once] using notDone
  simp [AffineFrame.screen,post,bad]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem relay_closes : close relay=secondRound := by
  have stable : step secondRound=secondRound := by
    have first : byBinary secondRound=secondRound := by
      rw [replay_binary (bounded _ (by simp))]
      decide
    rw [step,first,second_affine_fixed]
  have afterTwo : step^[2] relay=secondRound := by
    rw [Function.iterate_succ_apply',Function.iterate_one,first_step,second_step]
  unfold close
  rw [show volume relay=13+2 by decide,Function.iterate_add_apply,afterTwo,Function.iterate_fixed stable]

theorem relay_accepted : inspect (close relay)=some true := by
  rw [relay_closes]
  have h : secondRound.eval Table.sem (fun v => v==1 || v==2 || v==4)=true := by decide
  have feasible := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨ProjectedPins.shadow_binary secondRound,_,ProjectedPins.shadow_sound h⟩
  have empty : hasEmpty secondRound=false := by decide
  have good : BinaryExact.ready secondRound=true := by decide
  simp [inspect,BinaryExact.direct,empty,feasible,good]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure
