import ResidualAffinePhaseMaskGramAlternationGuardedBoundary
import ResidualAffinePhaseMaskGramAlternationGuardedCycles

/-! Two distinct guards select the two directed paths supplying a boundary equality. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Paths

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Path build)
open Implication (binary roundTrip compatible representative chart selected equality)

set_option maxHeartbeats 1450000

def sameBits (x y : Nat) : Equations := [⟨[x,y],false⟩]

theorem sameBits_exact (x y : Nat) (a : Assignment) : (sameBits x y).Holds a ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;>
    simp [sameBits,AffineSystem.Holds,AffineEquation.Holds,hx,hy,Bool.add_eq_xor,Bool.zero_eq_false]

theorem chart_equal {f : CNF Nat} {x y : Nat}
    (xm : x ∈ f.distinctVars) (ym : y ∈ f.distinctVars)
    (xy : Path f (x,true) (y,true)) (yx : Path f (y,true) (x,true)) :
    Nested (sameBits x y) (chart (build f) f.distinctVars) := by
  let o := build f
  let ns := f.distinctVars
  have reach (z : Nat) (s : Bool) : roundTrip o x z s = roundTrip o y z s := by
    apply Bool.eq_iff_iff.mpr
    simp only [o,Implication.mutual_paths]
    exact ⟨fun ⟨xz,zx⟩ => ⟨yx.trans xz,zx.trans xy⟩,
      fun ⟨yz,zy⟩ => ⟨xy.trans yz,zy.trans yx⟩⟩
  have reps : representative o ns x = representative o ns y := by
    unfold representative
    congr 1
    funext z
    simp only [compatible,reach]
  have own : compatible o x x = true := by
    have self : roundTrip o x x true = true := Implication.mutual_paths.mpr ⟨.refl,.refl⟩
    simp [compatible,self]
  obtain ⟨z,ze⟩ : ∃ z, representative o ns x = some z := by
    cases h : representative o ns x with
    | none =>
      exact ((List.find?_eq_none.mp h) x xm own).elim
    | some z => exact ⟨z,rfl⟩
  have ye : representative o ns y = some z := reps.symm.trans ze
  intro a on
  change (chart o ns).Holds a at on
  cases clash : o.1 with
  | true =>
    have no := on ⟨[],true⟩ (by simp [chart,clash])
    simp [AffineEquation.Holds,Bool.zero_eq_false] at no
  | false =>
    have xrow : (equality o x z).Holds a := by
      have found : selected o ns x ∈ chart o ns := by
        simpa only [chart,clash,Bool.false_eq_true,ite_false] using List.mem_map_of_mem (f := selected o ns) xm
      simpa [selected,ze] using on _ found
    have yrow : (equality o y z).Holds a := by
      have found : selected o ns y ∈ chart o ns := by
        simpa only [chart,clash,Bool.false_eq_true,ite_false] using List.mem_map_of_mem (f := selected o ns) ym
      simpa [selected,ye] using on _ found
    apply (sameBits_exact x y a).mpr
    have rhs := reach z true
    simp only [equality,AffineEquation.Holds,List.map_cons,List.map_nil,rhs] at xrow yrow
    exact add_right_cancel (xrow.trans yrow.symm)

theorem prepared_board (q : Query) : Nested q.1 (PairEnvelope.prepare q).1 := by
  intro a on
  exact ((holds_append ..).mp (RankOneClosure.iterate_board (Implication.strengthen q) _ a on)).2

theorem prepared_learn (q : Query) : Nested (Implication.learn q.2) (PairEnvelope.prepare q).1 := by
  intro a on
  exact ((holds_append ..).mp (RankOneClosure.iterate_board (Implication.strengthen q) _ a on)).1

theorem relaxed_learn (q : Query) : Nested (Implication.learn q.2) (PairEnvelope.relax q).1 := by
  intro a on
  exact prepared_learn q a (prepared_board (MinimumClause.normalize (PairEnvelope.prepare q)) a on)

def arc (x y : Nat) : Clause Nat := [(x,false),(y,true)]

def route (target : Nat) : Nat → List Nat → CNF Nat
  | x, [] => [arc x target]
  | x, y :: rest => arc x y :: route target y rest

theorem arc_step {f : CNF Nat} {x y : Nat} (used : arc x y ∈ f) : f.Implies (x,true) (y,true) := by
  refine ⟨arc x y,used,?_,?_,?_⟩ <;> simp [arc,Std.Sat.Literal.negate]

theorem route_reaches {f : CNF Nat} (x y : Nat) (interior : List Nat) (part : route y x interior ⊆ f) :
    Path f (x,true) (y,true) := by
  induction interior generalizing x with
  | nil => exact Relation.ReflTransGen.single (arc_step (part List.mem_cons_self))
  | cons z rest ih =>
    have step := Relation.ReflTransGen.single (arc_step (part List.mem_cons_self) : f.Implies (x,true) (z,true))
    exact step.trans (ih z (fun _ mem => part (List.mem_cons_of_mem _ mem)))

theorem route_binary (x y : Nat) (interior : List Nat) : ∀ c ∈ route y x interior, c.length = 2 := by
  induction interior generalizing x with
  | nil => simp [route,arc]
  | cons z rest ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | tail
    · rfl
    · exact ih z c tail

theorem route_labels (x y : Nat) (interior : List Nat) :
    ∀ c ∈ route y x interior, ∀ l ∈ c, l.1 ∈ x :: y :: interior := by
  induction interior generalizing x with
  | nil => simp only [route,arc,List.mem_cons,List.not_mem_nil,or_false]; grind
  | cons z rest ih =>
    intro c used l present
    rcases List.mem_cons.mp used with rfl | tail
    · rcases List.mem_cons.mp present with rfl | r
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp r
        simp
    · have names := ih z c tail l present
      simpa only [List.mem_cons,or_assoc,or_left_comm,or_comm] using (show l.1 = x ∨ l.1 ∈ z :: y :: rest from .inr names)

theorem route_avoids (x y : Nat) (interior : List Nat) {z : Nat} (away : z ∉ x :: y :: interior) :
    z ∉ (route y x interior).vars := by
  intro used
  obtain ⟨c,mem,b,lit⟩ := CNF.mem_vars.mp used
  exact away (route_labels x y interior c mem (z,b) lit)

theorem route_start {f : CNF Nat} (x y : Nat) (interior : List Nat) (part : route y x interior ⊆ f) :
    x ∈ f.distinctVars := by
  apply CNF.mem_distinctVars.mpr
  cases interior with
  | nil => exact CNF.mem_vars.mpr ⟨arc x y,part List.mem_cons_self,false,List.mem_cons_self⟩
  | cons z rest => exact CNF.mem_vars.mpr ⟨arc x z,part List.mem_cons_self,false,List.mem_cons_self⟩

theorem route_eval (x y : Nat) (interior : List Nat) (a : Assignment)
    (constant : ∀ z ∈ x :: y :: interior, a z = a x) : (route y x interior).eval a = true := by
  induction interior generalizing x with
  | nil =>
    have eq := constant y (by simp)
    cases h : a x <;> simp [route,arc,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,eq]
  | cons z rest ih =>
    have eq := constant z (by simp)
    have tail := ih z (fun w hw => (constant w (by
      simp only [List.mem_cons] at hw ⊢
      tauto)).trans eq.symm)
    cases h : a x <;> simp [route,arc,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,eq,tail]

structure SwitchPaths where
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  forward : Bool → List Nat
  backward : Bool → List Nat

def SwitchPaths.front (p : SwitchPaths) (b : Bool) : CNF Nat := route p.y p.x (p.forward b)

def SwitchPaths.back (p : SwitchPaths) (b : Bool) : CNF Nat := route p.x p.y (p.backward b)

def switch (f g : CNF Nat) (v : Nat) : CNF Nat := Cycles.tagged f v true ++ Cycles.tagged g v false

def SwitchPaths.query (p : SwitchPaths) : Query :=
  ([],switch (p.front false) (p.front true) p.u ++ switch (p.back false) (p.back true) p.v)

theorem SwitchPaths.width (p : SwitchPaths) : ∀ c ∈ p.query.2, c.length = 3 := by
  have taggedWidth {x y : Nat} {interior : List Nat} {v : Nat} {b : Bool} :
      ∀ c ∈ Cycles.tagged (route y x interior) v b, c.length = 3 := by
    intro c use
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp use
    simpa only [List.length_cons,route_binary x y interior row mem]
  intro c member
  rcases List.mem_append.mp member with front | back
  · exact (List.mem_append.mp front).elim (taggedWidth c) (taggedWidth c)
  · exact (List.mem_append.mp back).elim (taggedWidth c) (taggedWidth c)

def SwitchPaths.Private (p : SwitchPaths) (hidden : List Nat) : Prop :=
  p.u ≠ p.v ∧ p.x ∉ hidden ∧ p.y ∉ hidden ∧ p.u ∈ hidden ∧ p.v ∈ hidden ∧
    (∀ b, p.forward b ⊆ hidden ∧ p.backward b ⊆ hidden) ∧
    (∀ b, p.u ∉ p.forward b ∧ p.v ∉ p.forward b ∧ p.u ∉ p.backward b ∧ p.v ∉ p.backward b)

private theorem restrictAppend (f g : CNF Nat) (v : Nat) (b : Bool) :
    CNF.restrict (f ++ g) v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem switch_restrict {f g : CNF Nat} {v : Nat} (af : v ∉ f.vars) (ag : v ∉ g.vars) (b : Bool) :
    (switch f g v).restrict v b = if b then g else f := by
  have ff := Cycles.restrict_active af true
  have gg := Cycles.restrict_active ag false
  cases b
  · simpa [switch,restrictAppend,Cycles.restrict_satisfied,ff]
  · simpa [switch,restrictAppend,Cycles.restrict_satisfied,gg]

private theorem tag_avoids {f : CNF Nat} {u v : Nat} (different : u ≠ v) (away : u ∉ f.vars) (b : Bool) :
    u ∉ (Cycles.tagged f v b).vars := by
  intro present
  obtain ⟨r,mem,s,lit⟩ := CNF.mem_vars.mp present
  obtain ⟨c,inF,rfl⟩ := List.mem_map.mp mem
  rcases List.mem_cons.mp lit with hit | inC
  · exact different (congrArg Prod.fst hit)
  · exact away (CNF.mem_vars.mpr ⟨c,inF,s,inC⟩)

private theorem switch_other {f g : CNF Nat} {u v : Nat} (different : u ≠ v)
    (af : u ∉ f.vars) (ag : u ∉ g.vars) (b : Bool) : (switch f g v).restrict u b = switch f g v := by
  unfold switch
  rw [restrictAppend,CNF.restrict_eq_self_of_notMem_vars (tag_avoids different af true),
    CNF.restrict_eq_self_of_notMem_vars (tag_avoids different ag false)]

private theorem SwitchPaths.avoidances {p : SwitchPaths} {hidden : List Nat} (info : p.Private hidden) (b : Bool) :
    p.u ∉ (p.front b).vars ∧ p.v ∉ (p.front b).vars ∧ p.u ∉ (p.back b).vars ∧ p.v ∉ (p.back b).vars := by
  obtain ⟨_,hx,hy,hu,hv,_,absent⟩ := info
  obtain ⟨uf,vf,ub,vb⟩ := absent b
  have ux : p.u ≠ p.x := fun e => hx (e ▸ hu)
  have uy : p.u ≠ p.y := fun e => hy (e ▸ hu)
  have vx : p.v ≠ p.x := fun e => hx (e ▸ hv)
  have vy : p.v ≠ p.y := fun e => hy (e ▸ hv)
  exact ⟨route_avoids _ _ _ (by simp [ux,uy,uf]),route_avoids _ _ _ (by simp [vx,vy,vf]),
    route_avoids _ _ _ (by simp [uy,ux,ub]),route_avoids _ _ _ (by simp [vy,vx,vb])⟩

theorem SwitchPaths.sliced {p : SwitchPaths} {hidden : List Nat} (info : p.Private hidden) (a b : Bool) :
    (slice (slice p.query p.u a) p.v b).2 = p.front a ++ p.back b := by
  have front (s : Bool) : p.u ∉ (p.front s).vars := (avoidances info s).1
  have back (s : Bool) : p.v ∉ (p.back s).vars := (avoidances info s).2.2.2
  change ((switch (p.front false) (p.front true) p.u ++ switch (p.back false) (p.back true) p.v).restrict
    p.u a).restrict p.v b = p.front a ++ p.back b
  rw [restrictAppend,switch_restrict (front false) (front true),
    switch_other info.1 (avoidances info false).2.2.1 (avoidances info true).2.2.1,
    restrictAppend,switch_restrict (back false) (back true)]
  cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    CNF.restrict_eq_self_of_notMem_vars (avoidances info false).2.1,
    CNF.restrict_eq_self_of_notMem_vars (avoidances info true).2.1]

theorem SwitchPaths.cell_equal {p : SwitchPaths} {hidden : List Nat} (info : p.Private hidden) (a b : Bool) :
    Nested (sameBits p.x p.y) (PairEnvelope.cell p.query p.u p.v a b) := by
  let f := p.front a ++ p.back b
  have left : p.front a ⊆ f := fun _ h => List.mem_append_left _ h
  have right : p.back b ⊆ f := fun _ h => List.mem_append_right _ h
  have rows : binary f = f := by
    apply List.filter_eq_self.mpr
    intro c member
    have width := (List.mem_append.mp member).elim (route_binary _ _ _ c) (route_binary _ _ _ c)
    exact decide_eq_true_eq.mpr (show c.length ≤ 2 by omega)
  have computed : Nested (sameBits p.x p.y) (Implication.learn f) := by
    unfold Implication.learn
    rw [rows]
    exact chart_equal (route_start _ _ _ left) (route_start _ _ _ right)
      (route_reaches _ _ _ left) (route_reaches _ _ _ right)
  intro w on
  have learned := relaxed_learn (slice (slice p.query p.u a) p.v b) w on
  rw [sliced info a b] at learned
  exact computed w learned

theorem SwitchPaths.liftAssignment {p : SwitchPaths} {hidden : List Nat} (info : p.Private hidden)
    {a : Assignment} (equal : a p.x = a p.y) :
    ∃ w, AgreesOutside hidden w a ∧ AffineUnitPropagation.Holds p.query w := by
  obtain ⟨_,_,_,_,_,interiors,_⟩ := info
  let w : Assignment := fun z => if z ∈ hidden then a p.x else a z
  have wx : w p.x = a p.x := by simp [w]
  have wy : w p.y = a p.x := by simp [w,equal]
  have forward (b : Bool) : (p.front b).eval w = true := by
    apply route_eval
    intro z mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    rcases List.mem_cons.mp tail with rfl | inPath
    · exact wy.trans wx.symm
    · simp [w,(interiors b).1 inPath]
  have backward (b : Bool) : (p.back b).eval w = true := by
    apply route_eval
    intro z mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    rcases List.mem_cons.mp tail with rfl | inPath
    · exact wx.trans wy.symm
    · simpa [w,(interiors b).2 inPath] using wy.symm
  have switched (f g : CNF Nat) (v : Nat) (hf : f.eval w = true) (hg : g.eval w = true) :
      (switch f g v).eval w = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c mem
    rcases List.mem_append.mp mem with l | r
    · exact (CNF.eval_eq_true_iff ..).mp ((Cycles.tagged_eval ..).mpr (.inr hf)) c l
    · exact (CNF.eval_eq_true_iff ..).mp ((Cycles.tagged_eval ..).mpr (.inr hg)) c r
  refine ⟨w,fun z absent => by simp [w,absent],fun _ e => (List.not_mem_nil e).elim,?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c mem
  rcases List.mem_append.mp mem with l | r
  · exact (CNF.eval_eq_true_iff ..).mp (switched _ _ _ (forward false) (forward true)) c l
  · exact (CNF.eval_eq_true_iff ..).mp (switched _ _ _ (backward false) (backward true)) c r

theorem SwitchPaths.boundary_exact {p : SwitchPaths} {hidden : List Nat} (info : p.Private hidden) (a : Assignment) :
    (atPair ((p.query,(p.u,p.v)),hidden)).Holds a ↔ a p.x = a p.y := by
  constructor
  · intro on
    apply (sameBits_exact p.x p.y a).mp
    apply merge_least (frames := (pairFrames (p.query,(p.u,p.v))).map (fun F => AffineRows.project F hidden)) _ a on
    intro G projected b fit
    obtain ⟨F,original,rfl⟩ := List.mem_map.mp projected
    obtain ⟨c,agree,before⟩ := (AffineRows.project_exact F hidden b).mp fit
    have consequences : Nested (sameBits p.x p.y) F := by
      simp only [pairFrames,List.mem_cons,List.not_mem_nil,or_false] at original
      rcases original with rfl | rfl | rfl | rfl
      · exact cell_equal info false false
      · exact cell_equal info false true
      · exact cell_equal info true false
      · exact cell_equal info true true
    have same := (sameBits_exact ..).mp (consequences c before)
    exact (sameBits_exact ..).mpr ((agree _ info.2.1).symm.trans (same.trans (agree _ info.2.2.1)))
  · intro equal
    obtain ⟨w,agree,model⟩ := liftAssignment info equal
    have on := atPair_model ((p.query,(p.u,p.v)),hidden) model
    intro e he
    have read : e.vars.map w = e.vars.map a := List.map_congr_left fun z hz =>
      agree z (fun gone => projectFirst_omits _ _ gone e he hz)
    simpa only [AffineEquation.Holds,read] using on e he

theorem SwitchPaths.satisfiable {p : SwitchPaths} {hidden : List Nat} (info : p.Private hidden) :
    AffineClauseVolume.Satisfiable p.query := by
  obtain ⟨w,_,model⟩ := liftAssignment info (a := fun _ => false) rfl
  exact ⟨w,model⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Paths
