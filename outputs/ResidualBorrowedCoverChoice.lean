import ResidualBorrowedCoverGraphSolver
import CslibFrontier.Logics.Propositional.CNF.UnitPropagation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open scoped List

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def chosen (c : Catalog) (a : Nat → Bool) : Catalog := c.filter fun e => a e.1

def providers (c : Catalog) (r : Clause') : Catalog :=
  c.filter fun e => e.2.any (coveredBy r)

def demandRow (c : Catalog) (x : Nat) (r : Clause') : Clause' :=
  (x,false) :: (providers c r).map fun e => (e.1,true)

def demandsFor (c : Catalog) (e : Entry) : Rows :=
  (e.2.filter fun r => !thinRow r).map (demandRow c e.1)

def demands (c : Catalog) : Rows := c.flatMap (demandsFor c)

def incompatible (f : Rows) (x y : Nat) : Bool := (x != y) && !separated f x y

def denials (f : Rows) : Rows :=
  (pivots f).flatMap fun x => ((pivots f).filter (incompatible f x)).map fun y => [(x,false),(y,false)]

def board (f : Rows) (c : Catalog) : Rows := demands c ++ denials f

def pin (q : Rows) (seed : Nat) : Rows := [(seed,true)] :: q

def Covered (c : Catalog) (a : Nat → Bool) : Prop :=
  ∀ e ∈ c, a e.1 = true → ∀ r ∈ e.2, 3 < r.length →
    ∃ d ∈ c, a d.1 = true ∧ ∃ s ∈ d.2, coveredBy r s = true

private theorem demand_row_exact (c : Catalog) (x : Nat) (r : Clause') (a : Nat → Bool) :
    (demandRow c x r).eval a = true ↔ a x = false ∨
      ∃ d ∈ c, a d.1 = true ∧ ∃ s ∈ d.2, coveredBy r s = true := by
  simp only [demandRow,Clause.eval_cons,Bool.or_eq_true,Literal.eval,beq_iff_eq]
  apply or_congr_right
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,yes⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hl
    obtain ⟨inC,support⟩ := List.mem_filter.mp hd
    exact ⟨d,inC,yes,List.any_eq_true.mp support⟩
  · rintro ⟨d,inC,yes,support⟩
    exact ⟨(d.1,true),List.mem_map_of_mem (List.mem_filter.mpr ⟨inC,List.any_eq_true.mpr support⟩),yes⟩

theorem demands_exact (c : Catalog) (a : Nat → Bool) :
    (demands c).eval a = true ↔ Covered c a := by
  constructor
  · intro read e he needed r hr wide
    have under : r ∈ e.2.filter (fun r => !thinRow r) :=
      List.mem_filter.mpr ⟨hr,by simp [thinRow,Nat.not_le.mpr wide]⟩
    have used : demandRow c e.1 r ∈ demands c :=
      List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem under⟩
    have row := (CNF.eval_eq_true_iff ..).mp read _ used
    exact ((demand_row_exact ..).mp row).resolve_left (by simp [needed])
  · intro covers
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row used
    obtain ⟨e,he,localUse⟩ := List.mem_flatMap.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp localUse
    obtain ⟨inside,wide⟩ := List.mem_filter.mp hr
    apply (demand_row_exact ..).mpr
    cases on : a e.1 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (covers e he on r inside (by simpa [thinRow] using wide))

theorem incompatible_exact (f : Rows) (x y : Nat) :
    incompatible f x y = true ↔ x ≠ y ∧ ∃ r ∈ f, mentions x r = true ∧ mentions y r = true := by
  simp [incompatible,separated,affected,List.any_eq_true]

private theorem denial_row_mem (f : Rows) {x y : Nat} :
    [(x,false),(y,false)] ∈ denials f ↔
      x ∈ f.vars ∧ y ∈ f.vars ∧ incompatible f x y = true := by
  constructor
  · intro used
    obtain ⟨u,hu,hr⟩ := List.mem_flatMap.mp used
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hr
    simp only [List.cons.injEq,Prod.mk.injEq,and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨hy,clash⟩ := List.mem_filter.mp hv
    exact ⟨by simpa [pivots] using hu,by simpa [pivots] using hy,clash⟩
  · rintro ⟨hx,hy,clash⟩
    exact List.mem_flatMap.mpr ⟨x,by simpa [pivots] using hx,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨by simpa [pivots] using hy,clash⟩)⟩

private theorem denial_row_exact (x y : Nat) (a : Nat → Bool) :
    Clause.eval a [(x,false),(y,false)] = true ↔ a x = false ∨ a y = false := by
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem no_repeat_hits (f : Rows) (a : Nat → Bool) (r : Clause') :
    (hits ((chosen (catalog f) a).map Prod.fst) r).Nodup := by
  have shape : (chosen (catalog f) a).map Prod.fst = (pivots f).filter a := by
    simp [chosen,catalog,List.filter_map,Function.comp_def]
  simpa only [hits,shape,pivots] using ((List.nodup_dedup f.vars).filter a).filter (fun v => mentions v r)

private theorem chosen_mem (f : Rows) (a : Nat → Bool) (x : Nat) :
    x ∈ (chosen (catalog f) a).map Prod.fst ↔ x ∈ f.vars ∧ a x = true := by
  simp [chosen,catalog,pivots,List.filter_map,Function.comp_def]

theorem denials_exact (f : Rows) (a : Nat → Bool) :
    (denials f).eval a = true ↔ disjointRows f ((chosen (catalog f) a).map Prod.fst) = true := by
  rw [disjoint_rows_exact]
  constructor
  · intro pass r hr
    let hs := hits ((chosen (catalog f) a).map Prod.fst) r
    change hs.length ≤ 1
    cases eq : hs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have nx : x ∈ hs := by simp [eq]
        have ny : y ∈ hs := by simp [eq]
        obtain ⟨hx,mx⟩ := List.mem_filter.mp nx
        obtain ⟨hy,my⟩ := List.mem_filter.mp ny
        obtain ⟨xf,xt⟩ := (chosen_mem ..).mp hx
        obtain ⟨yf,yt⟩ := (chosen_mem ..).mp hy
        have no : hs.Nodup := no_repeat_hits f a r
        rw [eq] at no
        have apart : x ≠ y := fun same => (List.nodup_cons.mp no).1 (by simp [same])
        have bad := (incompatible_exact ..).mpr ⟨apart,r,hr,mx,my⟩
        have used := (denial_row_mem f).mpr ⟨xf,yf,bad⟩
        have out := (denial_row_exact ..).mp ((CNF.eval_eq_true_iff ..).mp pass _ used)
        simp [xt,yt] at out
  · intro disjoint
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    obtain ⟨yf,bad⟩ := List.mem_filter.mp hy
    obtain ⟨apart,row,inside,mx,my⟩ := (incompatible_exact ..).mp bad
    have xf : x ∈ f.vars := by simpa [pivots] using hx
    have yy : y ∈ f.vars := by simpa [pivots] using yf
    apply (denial_row_exact ..).mpr
    by_cases xt : a x = true
    · refine Or.inr (Bool.eq_false_iff.mpr fun yt => ?_)
      let hs := hits ((chosen (catalog f) a).map Prod.fst) row
      have inX : x ∈ hs := List.mem_filter.mpr ⟨(chosen_mem ..).mpr ⟨xf,xt⟩,mx⟩
      have inY : y ∈ hs := List.mem_filter.mpr ⟨(chosen_mem ..).mpr ⟨yy,yt⟩,my⟩
      have size : hs.length ≤ 1 := disjoint row inside
      obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm size (List.length_pos_of_mem inX))
      rw [eq] at inX inY
      exact apart ((List.mem_singleton.mp inX).trans (List.mem_singleton.mp inY).symm)
    · exact Or.inl (Bool.eq_false_iff.mpr xt)

theorem pinned_board_exact (f : Rows) (seed : Nat) (a : Nat → Bool) :
    (pin (board f (catalog f)) seed).eval a = true ↔ a seed = true ∧ Covered (catalog f) a ∧
      disjointRows f ((chosen (catalog f) a).map Prod.fst) = true := by
  simp [pin,board,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,CNF.eval_append,
    demands_exact,denials_exact]

/-- An iterative implementation with the same reduced formula and a reversed unit trail. -/
def trailStep (p : Clause' × Rows) : Clause' × Rows :=
  match p.2.findUnit? with
  | none => p
  | some l => (l :: p.1,p.2.restrict l.1 l.2)

def unitRun (q : Rows) : Clause' × Rows := trailStep^[q.length] ([],q)

private theorem trail_loop (q : Rows) (trail : Clause') (fuel : Nat) :
    trailStep^[fuel] (trail,q) =
      ((CNF.unitPropagateWithTrailAux fuel q).1.reverse ++ trail,
        (CNF.unitPropagateWithTrailAux fuel q).2) := by
  induction fuel generalizing q trail with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases found : q.findUnit? with
    | none =>
      have stable (n : Nat) : trailStep^[n] (trail,q) = (trail,q) := by
        induction n with
        | zero => rfl
        | succ n ih => simpa only [Function.iterate_succ_apply,trailStep,found] using ih
      simp [trailStep,found,CNF.unitPropagateWithTrailAux,stable]
    | some l =>
      simp only [trailStep,found,CNF.unitPropagateWithTrailAux,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih ..

theorem unit_run_exact (q : Rows) : unitRun q = (q.unitTrail.reverse,q.unitPropagate) := by
  simpa only [unitRun,CNF.unitTrail,CNF.unitPropagate,CNF.unitPropagateWithTrail,List.append_nil]
    using trail_loop q [] q.length

def readModel (p : Clause' × Rows) (v : Nat) : Bool :=
  if p.1.contains (v,true) then true else
  if p.1.contains (v,false) then false else TwoSAT.assignment p.2 v

def recover (q : Rows) (ns : List Nat) : Option (List Nat) :=
  let run := unitRun q
  if TwoSAT.solve run.2 then some (ns.filter (readModel run)) else none

private theorem read_reconstruct {q : Rows} (sat : q.unitPropagate.eval (TwoSAT.assignment q.unitPropagate) = true) :
    q.eval (readModel (unitRun q)) = true := by
  rw [unit_run_exact]
  apply (CNF.eval_unitPropagate_iff ..).mp
  constructor
  · intro l seen
    rcases l with ⟨v,b⟩
    cases b with
    | false =>
      have apart : (v,true) ∉ q.unitTrail := by
        intro both
        have distinct := q.unitTrail_nodup_vars
        have eq := (List.inj_on_of_nodup_map distinct seen both (by rfl))
        simp at eq
      simp [readModel,apart,seen]
    | true => simp [readModel,seen]
  · have same : q.unitPropagate.eval (readModel (q.unitTrail.reverse,q.unitPropagate)) =
        q.unitPropagate.eval (TwoSAT.assignment q.unitPropagate) := by
      apply CNF.eval_congr
      intro v hv
      have absent (b : Bool) : (v,b) ∉ q.unitTrail := by
        intro h
        have keep := q.vars_unitPropagate_subset (List.mem_toFinset.mpr hv)
        exact (Finset.mem_sdiff.mp keep).2 (List.mem_toFinset.mpr (List.mem_map_of_mem h))
      simp [readModel,absent]
    exact same.trans sat

theorem recover_sound {q : Rows} {ns vs : List Nat} (scope : q.vars ⊆ ns)
    (hit : recover q ns = some vs) : q.eval vs.contains = true := by
  unfold recover at hit
  dsimp only at hit
  split at hit
  next yes =>
    have binary := (TwoSAT.solve_eq_true_iff _).mp yes
    have rd : q.unitPropagate.eval (TwoSAT.assignment q.unitPropagate) = true := by
      rw [unit_run_exact] at binary
      exact TwoSAT.eval_assignment_of_satisfiable binary.1 binary.2
    have sat := read_reconstruct rd
    have eq : (ns.filter (readModel (unitRun q))) = vs := Option.some.inj hit
    rw [← eq]
    suffices same : q.eval (ns.filter (readModel (unitRun q))).contains =
        q.eval (readModel (unitRun q)) from same.trans sat
    apply CNF.eval_congr
    intro v hv
    simp [scope hv]
  next => contradiction

theorem recover_binary_complete {q : Rows} (ns : List Nat)
    (thin : ∀ r ∈ q.unitPropagate, r.length ≤ 2) :
    (recover q ns).isSome = true ↔ q.Satisfiable := by
  have flag : (recover q ns).isSome = TwoSAT.solve q.unitPropagate := by
    simp only [recover,unit_run_exact]
    cases TwoSAT.solve q.unitPropagate <;> rfl
  rw [flag,TwoSAT.solve_eq_true_iff,and_iff_right thin,CNF.satisfiable_unitPropagate_iff]

#print axioms demands_exact
#print axioms incompatible_exact
#print axioms denials_exact
#print axioms pinned_board_exact
#print axioms unit_run_exact
#print axioms recover_sound
#print axioms recover_binary_complete

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice
