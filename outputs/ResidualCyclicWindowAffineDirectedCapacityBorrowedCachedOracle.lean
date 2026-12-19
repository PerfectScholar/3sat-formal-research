import ResidualCyclicWindowAffineDirectedCapacityBorrowedSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

abbrev PinOracle := Oracle × Lit

/-- Query the common binary frame with one assumption and two selected literals. -/
def pinCompatible (q : PinOracle) (x y : Lit) : Bool :=
  compatible q.1 q.2 x && compatible q.1 q.2 y && compatible q.1 x y

private theorem unit_binary {f : CNF Nat} (thin : Binary f) (p : Lit) :
    Binary (pinned f p) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | past
  · change 1 ≤ 2
    decide
  · exact thin _ past

private theorem pair_realized {f : CNF Nat} (thin : Binary f) (x y : Lit) :
    compatible (GuardImplicationTable.build f) x y = true ↔
      ∃ a, f.eval a = true ∧ a x.1 = x.2 ∧ a y.1 = y.2 := by
  rw [compatible, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (GuardImplicationTable.precedes (GuardImplicationTable.build f) x y.negate = true) ↔ _
  rw [GuardImplicationTable.precedes_exact thin]
  constructor
  · intro denied
    by_contra no
    apply denied
    intro a body left
    exact (Literal.eval_eq_true_iff ..).mpr ((holds_negate a y).mpr fun right =>
      no ⟨a,body,(Literal.eval_eq_true_iff ..).mp left,right⟩)
  · rintro ⟨a,body,left,right⟩ implies
    exact (holds_negate a y).mp
      ((Literal.eval_eq_true_iff ..).mp (implies a body ((Literal.eval_eq_true_iff ..).mpr left))) right

private theorem reuse_for_pin {f : CNF Nat} (thin : Binary f) (p x y : Lit) :
    compatible (GuardImplicationTable.build (pinned f p)) x y =
      Shared.check (GuardImplicationTable.build f) [p,x,y] := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_realized (unit_binary thin p), Shared.pairwise_extend thin, viable_exact thin]
  have unit (a : Nat → Bool) : (pinned f p).eval a = true ↔ a p.1 = p.2 ∧ f.eval a = true := by
    simp only [pinned,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_eq_true,
      Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨a,pins,left,right⟩
    obtain ⟨on,body⟩ := (unit a).mp pins
    refine ⟨a,body,?_⟩
    intro l used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> assumption
  · rintro ⟨a,body,holds⟩
    exact ⟨a,(unit a).mpr ⟨holds p (by simp),body⟩,holds x (by simp),holds y (by simp)⟩


theorem pin_compatible_exact {f : CNF Nat} (thin : Binary f) (p x y : Lit) :
    pinCompatible (GuardImplicationTable.build f,p) x y =
      compatible (GuardImplicationTable.build (pinned f p)) x y := by
  rw [reuse_for_pin thin]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro passed
    have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1
    have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).2
    have c := (Bool.and_eq_true_iff.mp passed).2
    have pair (u v : Lit) := pair_realized thin u v
    obtain ⟨m, hm, mp, mx⟩ := (pair p x).mp a
    obtain ⟨n, hn, np, ny⟩ := (pair p y).mp b
    obtain ⟨k, hk, kx, ky⟩ := (pair x y).mp c
    have pp := (pair p p).mpr ⟨m,hm,mp,mp⟩
    have xp := (pair x p).mpr ⟨m,hm,mx,mp⟩
    have xx := (pair x x).mpr ⟨m,hm,mx,mx⟩
    have yp := (pair y p).mpr ⟨n,hn,ny,np⟩
    have yy := (pair y y).mpr ⟨n,hn,ny,ny⟩
    have yx := (pair y x).mpr ⟨k,hk,ky,kx⟩
    have live : (GuardImplicationTable.build f).1 = false := Bool.eq_false_iff.mpr
      (fun no => (GuardImplicationTable.conflict_exact thin).mp no ⟨m,hm⟩)
    simp [Shared.check,pp,a,b,xp,xx,c,yp,yx,yy,live]
  · intro good
    have all := (Bool.and_eq_true_iff.mp good).2
    have hit (u v : Lit) (hu : u ∈ [p,x,y]) (hv : v ∈ [p,x,y]) :=
      List.all_eq_true.mp (List.all_eq_true.mp all u hu) v hv
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨hit p x (by simp) (by simp),hit p y (by simp) (by simp)⟩,hit x y (by simp) (by simp)⟩

private def summarize (o : Oracle) (extra : CNF Nat) : CNF Nat :=
  let active := GuardImplicationTable.vertices extra
  active.flatMap fun x =>
    (active.filter (GuardImplicationTable.path o.2 x)).map fun y => [x.negate,y]

private theorem summarize_mem (o : Oracle) (extra : CNF Nat) (r : Clause Nat) :
    r ∈ summarize o extra ↔ ∃ x y : Lit, x.1 ∈ extra.vars ∧ y.1 ∈ extra.vars ∧
      GuardImplicationTable.path o.2 x y = true ∧ r = [x.negate,y] := by
  simp only [summarize,List.mem_flatMap,List.mem_map,List.mem_filter,GuardImplicationTable.vertices_mem]
  constructor
  · rintro ⟨x,hx,y,⟨hy,p⟩,rfl⟩
    exact ⟨x,y,hx,hy,p,rfl⟩
  · rintro ⟨x,y,hx,hy,p,rfl⟩
    exact ⟨x,hx,y,⟨hy,p⟩,rfl⟩

private theorem literal_twice (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem summarize_preserves {base extra : CNF Nat} (thin : Binary base)
    (live : base.Satisfiable) :
    (base ++ extra).Satisfiable ↔
      (extra ++ summarize (GuardImplicationTable.build base) extra).Satisfiable := by
  let o := GuardImplicationTable.build base
  constructor
  · rintro ⟨a,h⟩
    have both : base.eval a = true ∧ extra.eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using h
    obtain ⟨given,added⟩ := both
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨added,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨x,y,_,_,p,rfl⟩ := (summarize_mem o extra r).mp hr
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases yes : a x.1 = x.2
    · exact ⟨y,by simp,CNF.eval_of_reach given ((GuardImplicationTable.path_exact base x y).mp p) yes⟩
    · exact ⟨x.negate,by simp,(holds_negate a x).mpr yes⟩
  · rintro ⟨a,h⟩
    have both : extra.eval a = true ∧ (summarize o extra).eval a = true :=
      Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using h)
    let pins : Clause Nat := extra.distinctVars.map fun v => (v,a v)
    have requested {x : Lit} (h : x ∈ pins) : x.1 ∈ extra.vars ∧ a x.1 = x.2 := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact ⟨CNF.mem_distinctVars.mp hv,rfl⟩
    have safe {x y : Lit} (hx : x ∈ pins) (hy : y ∈ pins) :
        GuardImplicationTable.path o.2 x y.negate = false := by
      apply Bool.eq_false_iff.mpr
      intro path
      have used := (summarize_mem o extra [x.negate,y.negate]).mpr
        ⟨x,y.negate,(requested hx).1,(requested hy).1,path,rfl⟩
      obtain ⟨z,hz,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp both.2 _ used)
      rcases List.mem_pair.mp hz with rfl | rfl
      · exact (holds_negate a x).mp on (requested hx).2
      · exact (holds_negate a y).mp on (requested hy).2
    have coherent : Shared.check o pins = true := by
      have ok : o.1 = false := Bool.eq_false_iff.mpr (fun no =>
        (GuardImplicationTable.conflict_exact thin).mp no live)
      refine Bool.and_eq_true_iff.mpr ⟨by simp [ok],List.all_eq_true.mpr ?_⟩
      intro x hx
      apply List.all_eq_true.mpr
      intro y hy
      simp only [compatible,GuardImplicationTable.precedes,literal_twice,ok,
        safe hx hx,safe hy hy,safe hx hy]
      decide
    have extendable : viable base pins = true := by
      rw [← Shared.pairwise_extend thin pins]
      exact coherent
    obtain ⟨a',prior,agrees⟩ := (viable_exact thin pins).mp extendable
    have later : extra.eval a' = extra.eval a := by
      apply CNF.eval_congr
      intro v used
      exact agrees (v,a v) (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used))
    exact ⟨a',by simp [CNF.eval_append,prior,later,both.1]⟩


private theorem summarize_width (o : Oracle) (extra : CNF Nat) : Binary (summarize o extra) := by
  intro r used
  obtain ⟨_,_,_,_,_,rfl⟩ := (summarize_mem ..).mp used
  exact le_rfl

private theorem summarize_vars (o : Oracle) (extra : CNF Nat) :
    (summarize o extra).vars ⊆ extra.vars := by
  intro v seen
  obtain ⟨r,hr,b,read⟩ := CNF.mem_vars.mp seen
  obtain ⟨x,y,hx,hy,_,rfl⟩ := (summarize_mem ..).mp hr
  rcases List.mem_pair.mp read with left | right
  · have eq : v = x.1 := congrArg Prod.fst left
    rwa [eq]
  · have eq : v = y.1 := congrArg Prod.fst right
    rwa [eq]

private theorem first_occurrences (xs : List Nat) :
    selectDistinct xs (List.replicate xs.length true) =
      (xs.zipIdx.filter fun e => decide (xs.idxOf e.1 = e.2)).map Prod.fst := by
  unfold selectDistinct
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro e used
  obtain ⟨a,k⟩ := e
  have atIndex := List.mem_zipIdx_iff_getElem?.mp used
  have lt : k < xs.length := List.getElem?_eq_some_iff.mp atIndex |>.choose
  simp [List.getD_eq_getElem?_getD,List.getElem?_replicate_of_lt lt]

private theorem support_preserved (o : Oracle) (extra : CNF Nat) :
    (extra ++ summarize o extra).distinctVars = extra.distinctVars := by
  have same (xs ys : List Nat) (covers : ys ⊆ xs) :
      selectDistinct (xs ++ ys) (List.replicate (xs ++ ys).length true) =
        selectDistinct xs (List.replicate xs.length true) := by
    rw [first_occurrences,first_occurrences,List.zipIdx_append,List.filter_append]
    have front : xs.zipIdx.filter (fun e => decide ((xs ++ ys).idxOf e.1 = e.2)) =
        xs.zipIdx.filter (fun e => decide (xs.idxOf e.1 = e.2)) := by
      apply List.filter_congr
      intro e used
      have mem : e.1 ∈ xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used)
      rw [List.idxOf_append_of_mem mem]
    have back : (ys.zipIdx xs.length).filter (fun e => decide ((xs ++ ys).idxOf e.1 = e.2)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e used
      obtain ⟨lower,_,name⟩ := List.mem_zipIdx used
      have mem : e.1 ∈ xs := covers (by rw [name]; exact List.getElem_mem _)
      rw [List.idxOf_append_of_mem mem]
      have lt := List.idxOf_lt_length_iff.mpr mem
      simp only [decide_eq_true_eq]
      exact Nat.ne_of_lt (lt.trans_le lower)
    simp [front,back]
  simpa only [CNF.distinctVars,CNF.vars_append] using same extra.vars (summarize o extra).vars (summarize_vars o extra)

private theorem appended_implication (a b : CNF Nat) (x y : Lit) :
    (a ++ b).Implies x y ↔ a.Implies x y ∨ b.Implies x y := by
  constructor
  · rintro ⟨r,hr,left,right,only⟩
    exact (List.mem_append.mp hr).imp (fun used => ⟨r,used,left,right,only⟩)
      (fun used => ⟨r,used,left,right,only⟩)
  · rintro (⟨r,hr,left,right,only⟩ | ⟨r,hr,left,right,only⟩)
    · exact ⟨r,List.mem_append_left _ hr,left,right,only⟩
    · exact ⟨r,List.mem_append_right _ hr,left,right,only⟩

private theorem summarized_implication (base extra : CNF Nat) (x y : Lit)
    (hx : x.1 ∈ extra.vars) (hy : y.1 ∈ extra.vars) :
    (summarize (GuardImplicationTable.build base) extra).Implies x y ↔
      GuardImplicationTable.Path base x y := by
  constructor
  · rintro ⟨r,hr,left,right,only⟩
    obtain ⟨u,v,_,_,path,rfl⟩ := (summarize_mem ..).mp hr
    have forwards := (GuardImplicationTable.path_exact base u v).mp path
    have backwards := CNF.reach_negate forwards
    rcases List.mem_pair.mp left with e | e
    · have same : x = u := by simpa only [literal_twice] using congrArg Std.Sat.Literal.negate e
      subst x
      have hit := only v (by simp)
      rcases hit with hv | hv
      · rcases List.mem_pair.mp right with hy' | hy'
        · rwa [hy',← hv]
        · rwa [hy']
      · rwa [← hv]
    · rcases List.mem_pair.mp right with z | z
      · have same : x = v.negate := by simpa only [literal_twice] using congrArg Std.Sat.Literal.negate e
        rwa [same,z]
      · have h := only u.negate (by simp)
        have fold : u.negate = v := h.elim (·.trans e) (·.trans z)
        have same : x = v.negate := by simpa only [literal_twice] using congrArg Std.Sat.Literal.negate e
        rw [same,z,← fold]
        simpa only [literal_twice,← fold] using backwards
  · intro route
    refine ⟨[x.negate,y],(summarize_mem ..).mpr
      ⟨x,y,hx,hy,(GuardImplicationTable.path_exact base x y).mpr route,rfl⟩,by simp,by simp,?_⟩
    intro z used
    exact List.mem_pair.mp used

/-- Combine added arcs with old reachability directly on the added support. -/
def overlay (o : Oracle) (extra : CNF Nat) : GuardImplicationTable.Graph :=
  let ls := GuardImplicationTable.vertices extra
  (ls,GuardImplicationTable.recordRows ls fun x =>
    ls.filter fun y => GuardImplicationTable.path o.2 x y || TwoSAT.hasImpEdge extra x y)

theorem overlay_exact (base extra : CNF Nat) :
    overlay (GuardImplicationTable.build base) extra =
      GuardImplicationTable.graph (extra ++ summarize (GuardImplicationTable.build base) extra) := by
  have vertices : GuardImplicationTable.vertices
      (extra ++ summarize (GuardImplicationTable.build base) extra) =
        GuardImplicationTable.vertices extra := by
    unfold GuardImplicationTable.vertices
    rw [support_preserved]
  simp only [overlay,GuardImplicationTable.graph,vertices,GuardImplicationTable.recordRows]
  apply congrArg (Prod.mk (GuardImplicationTable.vertices extra))
  apply List.map_congr_left
  intro x seen
  congr 1
  apply List.filter_congr
  intro y present
  have hx := (GuardImplicationTable.vertices_mem extra x).mp seen
  have hy := (GuardImplicationTable.vertices_mem extra y).mp present
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,TwoSAT.hasImpEdge_eq_true_iff,TwoSAT.hasImpEdge_eq_true_iff,
    appended_implication,summarized_implication base extra x y hx hy]
  exact (or_congr_left (GuardImplicationTable.path_exact base x y)).trans or_comm

theorem overlay_vertex_bound (o : Oracle) {extra : CNF Nat} (narrow : Binary extra) :
    (overlay o extra).1.length ≤ 4 * extra.length := by
  change (GuardImplicationTable.vertices extra).length ≤ _
  rw [GuardImplicationTable.vertices_size]
  have bound := CNF.numVars_le_mul_length narrow
  omega

def detectsConflict (o : Oracle) (extra : CNF Nat) : Bool :=
  o.1 || GuardImplicationTable.conflict extra (GuardImplicationTable.collect (overlay o extra))

theorem detects_conflict_exact {base extra : CNF Nat} (thin : Binary base) (narrow : Binary extra) :
    detectsConflict (GuardImplicationTable.build base) extra = true ↔ ¬ (base ++ extra).Satisfiable := by
  let o := GuardImplicationTable.build base
  let reduced := extra ++ summarize o extra
  change (o.1 || _) = true ↔ _
  by_cases closed : o.1 = true
  · have prior : ¬ base.Satisfiable := (GuardImplicationTable.conflict_exact thin).mp closed
    have joined : ¬ (base ++ extra).Satisfiable := by
      rintro ⟨a,h⟩
      have old : base.eval a = true := (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using h)).1
      exact prior ⟨a,old⟩
    rw [closed,Bool.true_or]
    exact iff_of_true rfl joined
  · have alive : base.Satisfiable := by
      by_contra no
      exact closed ((GuardImplicationTable.conflict_exact thin).mpr no)
    have small : Binary reduced := by
      intro r used
      rcases List.mem_append.mp used with prior | learned
      · exact narrow _ prior
      · exact summarize_width _ _ _ learned
    have noConflict : o.1 = false := Bool.eq_false_iff.mpr closed
    have empty : reduced.contains [] = extra.contains [] := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,reduced,List.mem_append]
      exact or_iff_left (fun h => by
        obtain ⟨_,_,_,_,_,eq⟩ := (summarize_mem ..).mp h
        contradiction)
    rw [noConflict,Bool.false_or,overlay_exact]
    change GuardImplicationTable.conflict extra (GuardImplicationTable.collect (GuardImplicationTable.graph reduced)) = true ↔ _
    have same (t : GuardImplicationTable.Rows) :
        GuardImplicationTable.conflict extra t = GuardImplicationTable.conflict reduced t := by
      unfold GuardImplicationTable.conflict
      rw [empty,support_preserved]
    rw [same,GuardImplicationTable.conflict_exact small]
    exact not_congr (summarize_preserves thin alive).symm

attribute [local irreducible] ComputableInPolyTime

private abbrev O := GuardImplicationTable.encOracle
private abbrev B := encBool
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev G := encPair R GuardImplicationTable.encRows
abbrev encPinOracle := encPair O L

theorem pin_compatible_poly :
    ComputableInPolyTime (fun p : PinOracle × (Lit × Lit) => pinCompatible p.1 p.2.1 p.2.2)
      (encPair encPinOracle (encPair L L)) B := by
  let a := fst encPinOracle (encPair L L)
  let l := snd encPinOracle (encPair L L)
  let a₁ := Shared.compatible_poly.comp (a.fst'.prod (a.snd'.prod l.fst'))
  let a₂ := Shared.compatible_poly.comp (a.fst'.prod (a.snd'.prod l.snd'))
  let a₃ := Shared.compatible_poly.comp (a.fst'.prod l)
  exact bool_and' (bool_and' a₁ a₂) a₃

theorem overlay_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => overlay p.1 p.2) (encPair O F) G := by
  let E := encPair (encPair O F) R
  let X := encPair E L
  let a := fst X L
  let y := snd X L
  let o := a.fst'.fst'.fst'
  let extra := a.fst'.fst'.snd'
  let x := a.snd'
  let edge := TwoSAT.computableInPolyTime_hasImpEdge extra x y
  let path := GuardImplicationTable.path_poly.comp (o.snd'.prod (x.prod y))
  let outgoing := filterWithInput
    (test := fun (p : ((Oracle × CNF Nat) × Clause Nat) × Lit) y =>
      GuardImplicationTable.path p.1.1.1.2 p.2 y || TwoSAT.hasImpEdge p.1.1.2 p.2 y)
    (fst E L).snd' (bool_or' path edge)
  let rows := mapWithInput (f := fun (p : (Oracle × CNF Nat) × Clause Nat) x =>
    (x,p.2.filter fun y => GuardImplicationTable.path p.1.1.2 x y || TwoSAT.hasImpEdge p.1.2 x y))
    (snd (encPair O F) R) ((snd E L).prod outgoing)
  exact ((snd (encPair O F) R).prod rows).comp (id'.prod (GuardImplicationTable.vertices_poly.comp (snd O F)))

attribute [local irreducible] overlay in
theorem detects_conflict_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => detectsConflict p.1 p.2) (encPair O F) B := by
  let closure := GuardImplicationTable.collect_poly.comp overlay_poly
  let check := GuardImplicationTable.conflict_poly.comp ((snd O F).prod closure)
  exact bool_or' (fst O F).fst' check

#print axioms pin_compatible_exact
#print axioms pin_compatible_poly
#print axioms overlay_exact
#print axioms overlay_vertex_bound
#print axioms detects_conflict_exact
#print axioms detects_conflict_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached
