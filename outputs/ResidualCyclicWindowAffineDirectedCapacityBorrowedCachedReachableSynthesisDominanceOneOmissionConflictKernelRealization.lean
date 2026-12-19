import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernel
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrixForcedTaggedDeletionEntry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow compatible_positive mutex_feasible in_positive_triple)

set_option maxRecDepth 18000
set_option maxHeartbeats 950000

abbrev Arc := Nat × Nat

def pivot (i : Nat) : Nat := 8*i+8
def risky (i : Nat) : Nat := 8*i+9
def quiet (i : Nat) : Nat := 8*i+10
def mainHost (i : Nat) : Nat := 8*i+11
def otherHost (i : Nat) : Nat := 8*i+12
def badge (i : Nat) : Nat := 8*i+13

def demand (i : Nat) : Clause Nat := [positive (pivot i),positive (risky i),positive (quiet i)]
def hostRow (i : Nat) : Clause Nat := [positive (mainHost i),positive (otherHost i)]
def guardRow (v : Nat) : Clause Nat := [positive v,positive 6,positive 7]

def recipe (i : Nat) : Plan :=
  ((demand i,positive (pivot i)),((positive (mainHost i),positive (risky i)),
    (positive (otherHost i),positive (quiet i))))

def edgeRestrictions (e : Arc) : List Arc :=
  [(risky e.1,risky e.2),(mainHost e.1,risky e.2),(mainHost e.2,risky e.1)]

def vertexRestrictions (v : Nat) : List Arc :=
  [(quiet v,5),(otherHost v,5),(risky v,badge v),(mainHost v,badge v)]

def restrictions (vertices : List Nat) (arcs : List Arc) : List Arc :=
  arcs.flatMap edgeRestrictions ++ vertices.flatMap vertexRestrictions

def base (vertices : List Nat) (arcs : List Arc) : CNF Nat :=
  (restrictions vertices arcs).map negativeRow

def targetList (vertices : List Nat) : CNF Nat :=
  vertices.map demand ++ guardRow 5 :: (vertices.map fun v => guardRow (badge v))

def mixed (vertices : List Nat) : CNF Nat := targetList vertices ++ vertices.map hostRow

def oracle (vertices : List Nat) (arcs : List Arc) : PinOracle :=
  (GuardImplicationTable.build (base vertices arcs),positive 3)

def oldPosition (vertices : List Nat) (arcs : List Arc) : Borrowed.Position :=
  Borrowed.prepare (pinned (base vertices arcs) (positive 3)) (mixed vertices)

def joined (arcs : List Arc) (i j : Nat) : Prop := (i,j) ∈ arcs ∨ (j,i) ∈ arcs

def loopless (arcs : List Arc) : Prop := ∀ e ∈ arcs, e.1 ≠ e.2

theorem mem_arcRestrictions {vs : List Nat} {arcs : List Arc} {e : Arc}
    (used : e ∈ restrictions vs arcs) :
    (∃ i j, (i,j) ∈ arcs ∧ (e = (risky i,risky j) ∨ e = (mainHost i,risky j) ∨ e = (mainHost j,risky i))) ∨
    (∃ k ∈ vs, e = (quiet k,5) ∨ e = (otherHost k,5) ∨ e = (risky k,badge k) ∨ e = (mainHost k,badge k)) := by
  rcases List.mem_append.mp used with edge | localEdge
  · obtain ⟨⟨i,j⟩,present,side⟩ := List.mem_flatMap.mp edge
    exact Or.inl ⟨i,j,present,by simpa [edgeRestrictions] using side⟩
  · obtain ⟨k,present,side⟩ := List.mem_flatMap.mp localEdge
    exact Or.inr ⟨k,present,by simpa [vertexRestrictions] using side⟩

private theorem restrictedArc {vs : List Nat} {arcs : List Arc} {e p : Arc}
    (visible : e ∈ arcs) (which : p ∈ edgeRestrictions e) : p ∈ restrictions vs arcs :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,visible,which⟩)

private theorem restrictedVertex {vs : List Nat} {arcs : List Arc} {v : Nat} {p : Arc}
    (visible : v ∈ vs) (which : p ∈ vertexRestrictions v) : p ∈ restrictions vs arcs :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,visible,which⟩)

theorem noSpecialEndpoint {vs : List Nat} {arcs : List Arc} {e : Arc}
    (used : e ∈ restrictions vs arcs) :
    e.1 ≠ 3 ∧ e.2 ≠ 3 ∧ e.1 ≠ 6 ∧ e.2 ≠ 6 ∧ e.1 ≠ 7 ∧ e.2 ≠ 7 := by
  rcases mem_arcRestrictions used with ⟨i,j,_,rfl | rfl | rfl⟩ | ⟨k,_,rfl | rfl | rfl | rfl⟩ <;>
    simp only [risky,mainHost,quiet,otherHost,badge] <;> omega

private theorem noPivotEndpoint {vs : List Nat} {arcs : List Arc} {e : Arc}
    (used : e ∈ restrictions vs arcs) (v : Nat) : e.1 ≠ pivot v ∧ e.2 ≠ pivot v := by
  rcases mem_arcRestrictions used with ⟨i,j,_,rfl | rfl | rfl⟩ | ⟨k,_,rfl | rfl | rfl | rfl⟩ <;>
    simp only [pivot,risky,mainHost,quiet,otherHost,badge] <;> omega

theorem noLoop {vs : List Nat} {arcs : List Arc} {e : Arc}
    (simple : loopless arcs) (used : e ∈ restrictions vs arcs) : e.1 ≠ e.2 := by
  rcases mem_arcRestrictions used with ⟨i,j,ij,side⟩ | ⟨k,_,side⟩
  · have distinct : i ≠ j := simple _ ij
    rcases side with rfl | rfl | rfl <;> simp only [risky,mainHost] <;> omega
  · rcases side with rfl | rfl | rfl | rfl <;> simp only [quiet,risky,mainHost,otherHost,badge] <;> omega

theorem pair_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x y : Nat) :
    pinCompatible (oracle vs arcs) (positive x) (positive y) = true ↔
      (x,y) ∉ restrictions vs arcs ∧ (y,x) ∉ restrictions vs arcs := by
  change pinCompatible (GuardImplicationTable.build ((restrictions vs arcs).map negativeRow),positive 3)
    (positive x) (positive y) = true ↔ _
  rw [compatible_positive]
  constructor
  · intro ok
    exact ⟨fun used => ok _ used ⟨by simp,by simp⟩,fun used => ok _ used ⟨by simp,by simp⟩⟩
  · intro ⟨one,two⟩ e used ⟨left,right⟩
    obtain ⟨h0,j0,_⟩ := noSpecialEndpoint used
    have different := noLoop simple used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    rcases left with l | l | l
    · exact h0 l
    · rcases right with r | r | r
      · exact j0 r
      · exact different (l.trans r.symm)
      · have eq : e = (x,y) := Prod.ext l r
        exact one (eq ▸ used)
    · rcases right with r | r | r
      · exact j0 r
      · have eq : e = (y,x) := Prod.ext l r
        exact two (eq ▸ used)
      · exact different (l.trans r.symm)

private theorem pinSymm {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x y : Nat) :
    pinCompatible (oracle vs arcs) (positive x) (positive y) =
      pinCompatible (oracle vs arcs) (positive y) (positive x) := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_exact simple,pair_exact simple,and_comm]

private theorem safe6 {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x : Nat) :
    pinCompatible (oracle vs arcs) (positive x) (positive 6) = true :=
  (pair_exact simple x 6).mpr ⟨fun h => (noSpecialEndpoint h).2.2.2.1 rfl,
    fun h => (noSpecialEndpoint h).2.2.1 rfl⟩

private theorem safe7 {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x : Nat) :
    pinCompatible (oracle vs arcs) (positive x) (positive 7) = true :=
  (pair_exact simple x 7).mpr ⟨fun h => (noSpecialEndpoint h).2.2.2.2.2 rfl,
    fun h => (noSpecialEndpoint h).2.2.2.2.1 rfl⟩

theorem safePivot {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x j : Nat) :
    pinCompatible (oracle vs arcs) (positive x) (positive (pivot j)) = true :=
  (pair_exact simple x (pivot j)).mpr ⟨fun h => (noPivotEndpoint h j).2 rfl,
    fun h => (noPivotEndpoint h j).1 rfl⟩

private theorem safeQuiet {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i x : Nat) (no5 : x ≠ 5) :
    pinCompatible (oracle vs arcs) (positive (quiet i)) (positive x) = true := by
  apply (pair_exact simple _ _).mpr
  constructor <;> intro edge <;>
    rcases mem_arcRestrictions edge with ⟨u,v,_,side⟩ | ⟨w,_,side⟩ <;>
    first
    | (rcases side with e | e | e <;>
        have first := congrArg Prod.fst e <;> have second := congrArg Prod.snd e <;>
        simp only [quiet,risky,mainHost] at first second <;> omega)
    | (rcases side with e | e | e | e <;>
        have first := congrArg Prod.fst e <;> have second := congrArg Prod.snd e <;>
        simp only [quiet,risky,mainHost,otherHost,badge] at first second <;> omega)

private theorem badQuietPin {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat} (hi : i ∈ vs) :
    pinCompatible (oracle vs arcs) (positive (quiet i)) (positive 5) = false := by
  apply Bool.eq_false_iff.mpr
  intro claim
  exact ((pair_exact simple _ _).mp claim).1
    (restrictedVertex hi (by simp [vertexRestrictions]))

private theorem badOtherHostPin {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat} (hi : i ∈ vs) :
    pinCompatible (oracle vs arcs) (positive (otherHost i)) (positive 5) = false := by
  apply Bool.eq_false_iff.mpr
  intro claim
  exact ((pair_exact simple _ _).mp claim).1
    (restrictedVertex hi (by simp [vertexRestrictions]))

private theorem safeFiveForHead {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i : Nat) :
    pinCompatible (oracle vs arcs) (positive (mainHost i)) (positive 5) = true := by
  apply (pair_exact simple _ _).mpr
  constructor <;> intro edge <;>
    rcases mem_arcRestrictions edge with ⟨u,v,_,side⟩ | ⟨w,_,side⟩ <;>
    first
    | (rcases side with e | e | e <;>
        have first := congrArg Prod.fst e <;> have second := congrArg Prod.snd e <;>
        simp only [risky,mainHost] at first second <;> omega)
    | (rcases side with e | e | e | e <;>
        have first := congrArg Prod.fst e <;> have second := congrArg Prod.snd e <;>
        simp only [risky,mainHost,quiet,otherHost,badge] at first second <;> omega)

private theorem safeFiveForRisky {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i : Nat) :
    pinCompatible (oracle vs arcs) (positive (risky i)) (positive 5) = true := by
  apply (pair_exact simple _ _).mpr
  constructor <;> intro edge <;>
    rcases mem_arcRestrictions edge with ⟨u,v,_,side⟩ | ⟨w,_,side⟩ <;>
    first
    | (rcases side with e | e | e <;>
        have first := congrArg Prod.fst e <;> have second := congrArg Prod.snd e <;>
        simp only [risky,mainHost] at first second <;> omega)
    | (rcases side with e | e | e | e <;>
        have first := congrArg Prod.fst e <;> have second := congrArg Prod.snd e <;>
        simp only [risky,mainHost,quiet,otherHost,badge] at first second <;> omega)

private theorem safeBadgeOff {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {x j : Nat}
    (bad : x ≠ risky j) (head : x ≠ mainHost j) :
    pinCompatible (oracle vs arcs) (positive x) (positive (badge j)) = true := by
  apply (pair_exact simple _ _).mpr
  constructor
  · intro edge
    rcases mem_arcRestrictions edge with ⟨u,v,_,side⟩ | ⟨w,_,side⟩
    · rcases side with eq | eq | eq <;> have snd := congrArg Prod.snd eq <;>
        simp only [badge,risky] at snd <;> omega
    · rcases side with eq | eq | eq | eq <;> have fst := congrArg Prod.fst eq <;>
        have snd := congrArg Prod.snd eq <;> simp only [badge,risky,mainHost] at fst snd bad head <;> omega
  · intro edge
    rcases mem_arcRestrictions edge with ⟨u,v,_,side⟩ | ⟨w,_,side⟩
    · rcases side with eq | eq | eq <;> have fst := congrArg Prod.fst eq <;>
        simp only [badge,risky,mainHost] at fst <;> omega
    · rcases side with eq | eq | eq | eq <;> have fst := congrArg Prod.fst eq <;>
        simp only [badge,risky,mainHost,quiet,otherHost] at fst <;> omega

private theorem tagClash {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat} (hi : i ∈ vs)
    {x : Nat} (which : x = risky i ∨ x = mainHost i) :
    pinCompatible (oracle vs arcs) (positive x) (positive (badge i)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases which with rfl | rfl <;> exact ((pair_exact simple _ _).mp yes).1
    (restrictedVertex hi (by simp [vertexRestrictions]))

theorem risky_compatibility {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i j : Nat) :
    pinCompatible (oracle vs arcs) (positive (risky i)) (positive (risky j)) = true ↔ ¬ joined arcs i j := by
  rw [pair_exact simple]
  constructor
  · rintro ⟨l,r⟩ (left | right)
    · exact l (restrictedArc left (by simp [edgeRestrictions]))
    · exact r (restrictedArc right (by simp [edgeRestrictions]))
  · intro none
    have forbid {a b : Nat} (rel : (a,b) ∉ arcs) : (risky a,risky b) ∉ restrictions vs arcs := by
      intro used
      rcases mem_arcRestrictions used with ⟨x,y,present,side⟩ | ⟨v,_,side⟩
      · rcases side with eq | eq | eq
        · have l := congrArg Prod.fst eq
          have r := congrArg Prod.snd eq
          simp only [risky] at l r
          have ae : a = x := by omega
          have be : b = y := by omega
          exact rel (ae.symm ▸ be.symm ▸ present)
        · have l := congrArg Prod.fst eq
          simp only [risky,mainHost] at l
          omega
        · have l := congrArg Prod.fst eq
          simp only [risky,mainHost] at l
          omega
      · rcases side with eq | eq | eq | eq <;> have l := congrArg Prod.fst eq <;>
          have r := congrArg Prod.snd eq <;> simp only [risky,quiet,otherHost,badge,mainHost] at l r <;> omega
    exact ⟨forbid (fun h => none (Or.inl h)),forbid (fun h => none (Or.inr h))⟩

private theorem hostClashOfJoined {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i j : Nat}
    (adj : joined arcs i j) :
    pinCompatible (oracle vs arcs) (positive (mainHost i)) (positive (risky j)) = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  apply ((pair_exact simple _ _).mp allowed).1
  rcases adj with h | h <;> exact restrictedArc h (by simp [edgeRestrictions])

private theorem diagonalFit {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x : Nat) :
    pinCompatible (oracle vs arcs) (positive x) (positive x) = true :=
  (pair_exact simple x x).mpr ⟨fun h => noLoop simple h rfl,fun h => noLoop simple h rfl⟩

theorem binary_base (vs : List Nat) (arcs : List Arc) : Binary (base vs arcs) := by
  intro r here
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp here
  exact le_rfl

private theorem trim_positive {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (xs : List Nat) :
    Cached.trim (oracle vs arcs) (xs.map positive) = xs.map positive := by
  apply List.filter_eq_self.mpr
  intro l used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
  exact diagonalFit simple x

theorem prepared_rows_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) :
    (Cached.prepare (oracle vs arcs) (mixed vs)).2 = (targetList vs,vs.map hostRow) := by
  have trim : (mixed vs).map (Cached.trim (oracle vs arcs)) = mixed vs := by
    calc
      _ = (mixed vs).map id := by
        apply List.map_congr_left
        intro r used
        rcases List.mem_append.mp used with long | short
        · rcases List.mem_append.mp long with ordinary | guards
          · obtain ⟨v,_,rfl⟩ := List.mem_map.mp ordinary
            exact trim_positive simple [pivot v,risky v,quiet v]
          · rcases List.mem_cons.mp guards with rfl | tags
            · exact trim_positive simple [5,6,7]
            · obtain ⟨v,_,rfl⟩ := List.mem_map.mp tags
              exact trim_positive simple [badge v,6,7]
        · obtain ⟨v,_,rfl⟩ := List.mem_map.mp short
          exact trim_positive simple [mainHost v,otherHost v]
      _ = _ := List.map_id _
  simp only [Cached.prepare,trim]
  simp [mixed,targetList,demand,guardRow,hostRow,List.filter_map,Function.comp_def]

theorem old_rows_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) :
    (oldPosition vs arcs).2 = (targetList vs,vs.map hostRow) :=
  (Synthesis.source_preparation (binary_base vs arcs) (positive 3) (mixed vs)).1.symm.trans
    (prepared_rows_exact simple)

private theorem stability_agrees (vs : List Nat) (arcs : List Arc) (r : Clause Nat) (d : Lit) (a : Move) :
    Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) (targetList vs) r d a =
    Cached.stable (oracle vs arcs) (targetList vs) r d a := by
  have eq x y : pinCompatible (oracle vs arcs) x y =
      Shared.compatible (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) x y :=
    pin_compatible_exact (binary_base vs arcs) (positive 3) x y
  simp only [Cached.stable,Borrowed.stable,eq]

theorem stable_of {o : PinOracle} {ds : CNF Nat} {r : Clause Nat} {d : Lit} {m : Move}
    (live : pinCompatible o m.2 m.2 = true)
    (moveSafe : ∀ s ∈ ds, s ≠ r → ∀ z ∈ s,
      pinCompatible o m.1 z = false ∨ pinCompatible o m.2 z = true) :
    Cached.stable o ds r d m = true := by
  unfold Cached.stable
  refine Bool.and_eq_true_iff.mpr ⟨live,List.all_eq_true.mpr ?_⟩
  intro s hs
  by_cases same : s = r
  · simp [same]
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro z hz
    rcases moveSafe s hs same z hz with rejected | accepts
    · simp [rejected]
    · simp [accepts]

private theorem main_move_stable {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat} (hi : i ∈ vs) :
    Cached.stable (oracle vs arcs) (targetList vs) (demand i) (positive (pivot i))
      (positive (mainHost i),positive (risky i)) = true := by
  refine stable_of (diagonalFit simple (risky i)) ?_
  intro r used _ z hz
  rcases List.mem_append.mp used with ordinary | guards
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ordinary
    obtain ⟨y,rfl,shape⟩ := in_positive_triple hz
    rcases shape with rfl | rfl | rfl
    · exact Or.inr (safePivot simple (risky i) j)
    · by_cases t : joined arcs i j
      · exact Or.inl (hostClashOfJoined simple t)
      · exact Or.inr ((risky_compatibility simple i j).mpr t)
    · apply Or.inr
      rw [pinSymm simple (risky i) (quiet j)]
      exact safeQuiet simple j (risky i) (by unfold risky; omega)
  · rcases List.mem_cons.mp guards with rfl | tags
    · obtain ⟨y,rfl,shape⟩ := in_positive_triple hz
      rcases shape with rfl | rfl | rfl
      · exact Or.inr (safeFiveForRisky simple i)
      · exact Or.inr (safe6 simple (risky i))
      · exact Or.inr (safe7 simple (risky i))
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tags
      obtain ⟨y,rfl,shape⟩ := in_positive_triple hz
      rcases shape with rfl | rfl | rfl
      · by_cases same : i = j
        · subst j
          exact Or.inl (tagClash simple hi (Or.inr rfl))
        · exact Or.inr (safeBadgeOff simple (by unfold risky; omega) (by unfold risky mainHost; omega))
      · exact Or.inr (safe6 simple (risky i))
      · exact Or.inr (safe7 simple (risky i))

private theorem quiet_move_stable {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat} (hi : i ∈ vs) :
    Cached.stable (oracle vs arcs) (targetList vs) (demand i) (positive (pivot i))
      (positive (otherHost i),positive (quiet i)) = true := by
  refine stable_of (diagonalFit simple (quiet i)) ?_
  intro r used _ z hz
  rcases List.mem_append.mp used with ordinary | guards
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ordinary
    obtain ⟨y,rfl,shape⟩ := in_positive_triple hz
    have different : y ≠ 5 := by simp only [pivot,risky,quiet] at shape; omega
    exact Or.inr (safeQuiet simple i y different)
  · rcases List.mem_cons.mp guards with rfl | tags
    · obtain ⟨y,rfl,shape⟩ := in_positive_triple hz
      rcases shape with rfl | rfl | rfl
      · exact Or.inl (badOtherHostPin simple hi)
      · exact Or.inr (safe6 simple (quiet i))
      · exact Or.inr (safe7 simple (quiet i))
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tags
      obtain ⟨y,rfl,shape⟩ := in_positive_triple hz
      have different : y ≠ 5 := by simp only [badge] at shape; omega
      exact Or.inr (safeQuiet simple i y different)

private theorem kept_demand (i : Nat) :
    remaining (demand i) (positive (pivot i)) = [positive (risky i),positive (quiet i)] := by
  have h : risky i ≠ pivot i := by unfold risky pivot; omega
  have j : quiet i ≠ pivot i := by unfold quiet pivot; omega
  simp [remaining,demand,positive,h,j]

theorem every_prescribed_recipe_valid {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat}
    (hi : i ∈ vs) : Valid (oldPosition vs arcs) (recipe i) := by
  constructor
  · rw [old_rows_exact simple]
    exact List.mem_append_left _ (List.mem_map_of_mem hi)
  · rw [old_rows_exact simple]
    exact List.mem_map_of_mem hi
  · change (remaining (demand i) (positive (pivot i))).length ≤ 2
    simp [kept_demand]
  · intro a used
    rw [old_rows_exact simple]
    change a.2 ∈ remaining (demand i) (positive (pivot i)) ∧
      Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) _ _ _ a = true
    rw [stability_agrees,kept_demand]
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨by simp [recipe],main_move_stable simple hi⟩
    · exact ⟨by simp [recipe],quiet_move_stable simple hi⟩

private theorem first_guards_available (vs : List Nat) (arcs : List Arc) (i j : Nat) :
    Shared.check (oracle vs arcs).1 (Reachable.antecedents (oracle vs arcs).2 (recipe i) (recipe j)
      (recipe i).2.1 (recipe j).2.1) = true := by
  change Shared.check (GuardImplicationTable.build ((restrictions vs arcs).map negativeRow))
    ([3,pivot i,pivot j,mainHost i,mainHost j].map positive) = true
  apply (mutex_feasible ..).mpr
  intro e seen ⟨_,second⟩
  rcases mem_arcRestrictions seen with ⟨a,b,_,rfl | rfl | rfl⟩ | ⟨u,_,rfl | rfl | rfl | rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,pivot,risky,mainHost,badge] at second <;>
    omega

theorem prescribed_pair_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i j : Nat) :
    Reachable.together (oracle vs arcs) (recipe i) (recipe j) = true ↔ ¬ joined arcs i j := by
  constructor
  · intro ok adj
    have different : recipe i ≠ recipe j := by
      intro eq
      have name : pivot i = pivot j := congrArg (fun q => (dropped q).1) eq
      have same : i = j := by unfold pivot at name; omega
      subst j
      exact adj.elim (fun h => simple _ h rfl) (fun h => simple _ h rfl)
    have comp := ((Reachable.together_exact ..).mp ok).resolve_left different
    have yes := comp (recipe i).2.1 (by simp) (recipe j).2.1 (by simp) (first_guards_available vs arcs i j)
    exact (risky_compatibility simple i j).mp yes adj
  · intro no
    apply (Reachable.together_exact ..).mpr
    apply Or.inr
    intro a ha b hb _
    rcases List.mem_pair.mp ha with rfl | rfl <;> rcases List.mem_pair.mp hb with rfl | rfl
    · exact (risky_compatibility simple i j).mpr no
    · change pinCompatible (oracle vs arcs) (positive (risky i)) (positive (quiet j)) = true
      rw [pinSymm simple (risky i) (quiet j)]
      exact safeQuiet simple j (risky i) (by unfold risky; omega)
    · exact safeQuiet simple i (risky j) (by unfold risky; omega)
    · exact safeQuiet simple i (quiet j) (by unfold quiet; omega)

def recipeList (vs : List Nat) : List Plan := vs.map recipe

theorem recipe_list_valid {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) :
    ∀ q ∈ recipeList vs, Valid (oldPosition vs arcs) q := by
  intro q here
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp here
  exact every_prescribed_recipe_valid simple hv


open PeerMatrix.Forced.Tagged (stableTransfers)

private theorem recipe_output_stability {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {q : Plan} (valid : Valid (oldPosition vs arcs) q) {a : Move} (ha : a ∈ [q.2.1,q.2.2]) :
    a.2 ∈ remaining (target q) (dropped q) ∧
      Cached.stable (oracle vs arcs) (targetList vs) (target q) (dropped q) a = true := by
  obtain ⟨out,stable⟩ := valid.outputs a ha
  rw [old_rows_exact simple] at stable
  change Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) _ _ _ _ = _ at stable
  rw [stability_agrees] at stable
  exact ⟨out,stable⟩

private theorem five_is_listed (vs : List Nat) : guardRow 5 ∈ targetList vs :=
  List.mem_append_right _ List.mem_cons_self

private theorem badge_is_listed {vs : List Nat} {i : Nat} (hi : i ∈ vs) : guardRow (badge i) ∈ targetList vs :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))

private theorem five_is_distinct (i : Nat) : guardRow 5 ≠ demand i := by
  intro eq
  have name : (5 : Nat) = pivot i := congrArg (fun r => (r.headD (positive 0)).1) eq
  unfold pivot at name
  omega

private theorem badge_is_distinct (i : Nat) : guardRow (badge i) ≠ demand i := by
  intro eq
  have name : badge i = pivot i := congrArg (fun r => (r.headD (positive 0)).1) eq
  unfold badge pivot at name
  omega

theorem recipe_for_pivot_is_unique_of_transfers {vs : List Nat} {arcs : List Arc}
    (simple : loopless arcs) {i : Nat} (hi : i ∈ vs) {q : Plan}
    (listed : witness q ∈ vs.map hostRow) (targetEq : target q = demand i)
    (dropEq : dropped q = positive (pivot i))
    (checks : ∀ a ∈ [q.2.1,q.2.2], a.2 ∈ remaining (target q) (dropped q) ∧
      ∀ z ∈ [5,badge i], pinCompatible (oracle vs arcs) (positive (pivot i)) (positive z) = true →
        pinCompatible (oracle vs arcs) a.1 (positive z) = true →
        pinCompatible (oracle vs arcs) a.2 (positive z) = true) : q = recipe i := by
  obtain ⟨j,_,witnessEq⟩ := List.mem_map.mp listed
  have host1 : q.2.1.1 = positive (mainHost j) :=
    congrArg (fun r => r.getD 0 (0,false)) witnessEq.symm
  have host2 : q.2.2.1 = positive (otherHost j) :=
    congrArg (fun r => r.getD 1 (0,false)) witnessEq.symm
  obtain ⟨kept1,move1⟩ := checks q.2.1 (by simp)
  obtain ⟨kept2,move2⟩ := checks q.2.2 (by simp)
  rw [targetEq,dropEq,kept_demand] at kept1 kept2
  have first : q.2.1.2 = positive (risky i) := by
    rcases List.mem_pair.mp kept1 with yes | no
    · exact yes
    · have dropFit : pinCompatible (oracle vs arcs) (positive (pivot i)) (positive 5) = true := by
        rw [pinSymm simple (pivot i) 5]
        exact safePivot simple 5 i
      have oldFit : pinCompatible (oracle vs arcs) q.2.1.1 (positive 5) = true := by
        rw [host1]
        exact safeFiveForHead simple j
      have forced := move1 5 (by simp) dropFit oldFit
      rw [no,badQuietPin simple hi] at forced
      contradiction
  have identify : i = j := by
    by_contra no
    have dropFit : pinCompatible (oracle vs arcs) (positive (pivot i)) (positive (badge i)) = true := by
      rw [pinSymm simple (pivot i) (badge i)]
      exact safePivot simple (badge i) i
    have oldFit : pinCompatible (oracle vs arcs) q.2.1.1 (positive (badge i)) = true := by
      rw [host1]
      exact safeBadgeOff simple (by unfold mainHost risky; omega) (by unfold mainHost; omega)
    have forced := move1 (badge i) (by simp) dropFit oldFit
    rw [first,tagClash simple hi (Or.inl rfl)] at forced
    contradiction
  subst j
  have second : q.2.2.2 = positive (quiet i) := by
    rcases List.mem_pair.mp kept2 with no | yes
    · have dropFit : pinCompatible (oracle vs arcs) (positive (pivot i)) (positive (badge i)) = true := by
        rw [pinSymm simple (pivot i) (badge i)]
        exact safePivot simple (badge i) i
      have oldFit : pinCompatible (oracle vs arcs) q.2.2.1 (positive (badge i)) = true := by
        rw [host2]
        exact safeBadgeOff simple (by unfold otherHost risky; omega) (by unfold otherHost mainHost; omega)
      have forced := move2 (badge i) (by simp) dropFit oldFit
      rw [no,tagClash simple hi (Or.inl rfl)] at forced
      contradiction
    · exact yes
  exact Prod.ext (Prod.ext targetEq dropEq) (Prod.ext (Prod.ext host1 first) (Prod.ext host2 second))

theorem recipe_for_pivot_is_unique {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) {q : Plan} (valid : Valid (oldPosition vs arcs) q)
    (targetEq : target q = demand i) (dropEq : dropped q = positive (pivot i)) :
    q = recipe i := by
  have listed := valid.witness_selected
  rw [old_rows_exact simple] at listed
  apply recipe_for_pivot_is_unique_of_transfers simple hi listed targetEq dropEq
  intro a ha
  obtain ⟨kept,stable⟩ := recipe_output_stability simple valid ha
  rw [targetEq,dropEq] at stable
  refine ⟨kept,?_⟩
  intro z hz dropFit hostFit
  rcases List.mem_pair.mp hz with rfl | rfl
  · exact stableTransfers stable (five_is_listed vs) (five_is_distinct i)
      (by simp [guardRow]) dropFit hostFit
  · exact stableTransfers stable (badge_is_listed hi) (badge_is_distinct i)
      (by simp [guardRow]) dropFit hostFit
private theorem some_read {p : Borrowed.Position} {q : Plan} (good : Valid p q)
    {a : Move} (h : a ∈ [q.2.1,q.2.2]) :
    ∃ out, Borrowed.read p (target q) (dropped q) a.1 = some out := by
  cases run : Borrowed.read p (target q) (dropped q) a.1 with
  | none =>
    obtain ⟨kept,stable⟩ := good.outputs a h
    exact (List.find?_eq_none.mp run a.2 kept stable).elim
  | some out => exact ⟨out,rfl⟩

private theorem trace_first_drop {p : Borrowed.Position} {q candidate : Plan} {tail : Clause Nat}
    (good : Valid p q) (starts : target q = dropped q :: tail)
    (hit : Borrowed.propose p (target q) = some candidate) :
    ∃ w ∈ p.2.2, Borrowed.readWitness p (target q) (dropped q) w = some candidate := by
  obtain ⟨a,ha⟩ := some_read good (a := q.2.1) (by simp)
  obtain ⟨b,hb⟩ := some_read good (a := q.2.2) (by simp)
  have witnessHit : Borrowed.readWitness p (target q) (dropped q) (witness q) =
      some ((target q,dropped q),((q.2.1.1,a),(q.2.2.1,b))) := by
    simp [Borrowed.readWitness,witness,ha,hb]
  let query := p.2.2.findSome? (Borrowed.readWitness p (target q) (dropped q))
  have found : ∃ out, query = some out := by
    cases test : query with
    | none =>
      have no := List.findSome?_eq_none_iff.mp test _ good.witness_selected
      rw [witnessHit] at no
      contradiction
    | some out => exact ⟨out,rfl⟩
  obtain ⟨out,computed⟩ := found
  let picker (d : Lit) :=
    if (remaining (target q) d).length ≤ 2 then p.2.2.findSome? (Borrowed.readWitness p (target q) d) else none
  have queryResult : picker (dropped q) = some out := by
    change (if (remaining (target q) (dropped q)).length ≤ 2 then query else none) = _
    rw [ite_eq_left good.small,computed]
  have hit' : (target q).findSome? picker = some candidate := hit
  rw [starts,List.findSome?_cons,queryResult] at hit'
  have eq : out = candidate := Option.some.inj hit'
  exact eq ▸ List.exists_of_findSome?_eq_some computed

private theorem witness_read_drop {p : Borrowed.Position} {r w : Clause Nat} {d : Lit} {q : Plan}
    (made : Borrowed.readWitness p r d w = some q) : dropped q = d := by
  unfold Borrowed.readWitness at made
  by_cases valid : w.length = 2
  · have pass : (w.length == 2) = true := beq_iff_eq.mpr valid
    rw [ite_eq_left pass] at made
    obtain ⟨a,_,later⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp later
    rfl
  · simp [beq_iff_eq,valid] at made

def actualPlans (vs : List Nat) (arcs : List Arc) : List Plan :=
  Cached.plans (Cached.prepare (oracle vs arcs) (mixed vs))

private theorem actual_eq_original (vs : List Nat) (arcs : List Arc) :
    actualPlans vs arcs = Borrowed.plans (oldPosition vs arcs) :=
  (Synthesis.source_preparation (binary_base vs arcs) (positive 3) (mixed vs)).2

theorem actual_proposes_recipe {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {i : Nat} (hi : i ∈ vs) :
    recipe i ∈ actualPlans vs arcs := by
  have known := every_prescribed_recipe_valid simple hi
  obtain ⟨other,hit⟩ := PeerMatrix.Forced.Tagged.Deletion.Entry.valid_row_is_proposed known (by simp [recipe,demand,dropped,target])
  have seen := (Borrowed.propose_valid known.selected hit)
  obtain ⟨_,_,made⟩ := trace_first_drop known rfl hit
  have eq := recipe_for_pivot_is_unique simple hi seen.2 seen.1 (witness_read_drop made)
  rw [actual_eq_original,← eq]
  exact List.mem_filterMap.mpr ⟨_,known.selected,hit⟩

private theorem actual_selected_witness {vs : List Nat} {arcs : List Arc} {q : Plan}
    (used : q ∈ actualPlans vs arcs) :
    Valid (oldPosition vs arcs) q ∧ Borrowed.propose (oldPosition vs arcs) (target q) = some q := by
  rw [actual_eq_original] at used
  obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp used
  have got := Borrowed.propose_valid hr hit
  exact ⟨got.2,got.1 ▸ hit⟩

theorem actual_vertex_recipe_unique {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) {q : Plan} (used : q ∈ actualPlans vs arcs) (row : target q = demand i) :
    q = recipe i := by
  obtain ⟨good,hit⟩ := actual_selected_witness used
  have source := every_prescribed_recipe_valid simple hi
  rw [row] at hit
  obtain ⟨_,_,made⟩ := trace_first_drop source rfl hit
  exact recipe_for_pivot_is_unique simple hi good row (witness_read_drop made)


theorem shape_of_target {vs : List Nat} {r : Clause Nat} (used : r ∈ targetList vs) :
    (∃ i ∈ vs, r = demand i) ∨ ∃ b, r = guardRow b ∧ b ≠ 6 ∧ b ≠ 7 := by
  rcases List.mem_append.mp used with vertex | guards
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp vertex
    exact Or.inl ⟨i,hi,rfl⟩
  · rcases List.mem_cons.mp guards with rfl | indexed
    · exact Or.inr ⟨5,rfl,by decide,by decide⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp indexed
      exact Or.inr ⟨badge j,rfl,by unfold badge; omega,by unfold badge; omega⟩

private theorem positive_target {vs : List Nat} {r : Clause Nat} (used : r ∈ targetList vs)
    {l : Lit} (hl : l ∈ r) : ∃ v, l = positive v := by
  rcases shape_of_target used with ⟨i,_,rfl⟩ | ⟨j,rfl,_,_⟩ <;>
    obtain ⟨v,eq,_⟩ := in_positive_triple hl <;> exact ⟨v,eq⟩

private def fillerRecipe (who b : Nat) : Plan :=
  ((guardRow b,positive b),((positive (mainHost who),positive 6),(positive (otherHost who),positive 6)))

private theorem kept_guard {b : Nat} (h6 : b ≠ 6) (h7 : b ≠ 7) :
    remaining (guardRow b) (positive b) = [positive 6,positive 7] := by
  simp [remaining,guardRow,positive,Ne.symm h6,Ne.symm h7]

private theorem filler_stable {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (b : Nat) (u : Lit) :
    Cached.stable (oracle vs arcs) (targetList vs) (guardRow b) (positive b) (u,positive 6) = true := by
  refine stable_of (diagonalFit simple 6) ?_
  intro r used _ z hz
  obtain ⟨v,rfl⟩ := positive_target used hz
  apply Or.inr
  change pinCompatible (oracle vs arcs) (positive 6) (positive v) = true
  rw [pinSymm simple 6 v]
  exact safe6 simple v

private theorem filler_legal {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {who b : Nat}
    (hw : who ∈ vs) (inRows : guardRow b ∈ targetList vs) (h6 : b ≠ 6) (h7 : b ≠ 7) :
    Valid (oldPosition vs arcs) (fillerRecipe who b) := by
  constructor
  · rw [old_rows_exact simple]
    exact inRows
  · rw [old_rows_exact simple]
    exact List.mem_map_of_mem hw
  · change (remaining (guardRow b) (positive b)).length ≤ 2
    simp [kept_guard h6 h7]
  · intro a used
    rw [old_rows_exact simple]
    change a.2 ∈ remaining (guardRow b) (positive b) ∧
      Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) _ _ _ a = true
    rw [stability_agrees,kept_guard h6 h7]
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨by simp [fillerRecipe],filler_stable simple b _⟩
    · exact ⟨by simp [fillerRecipe],filler_stable simple b _⟩

private theorem filler_read {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {b : Nat}
    (h6 : b ≠ 6) (h7 : b ≠ 7) (u : Lit) :
    Borrowed.read (oldPosition vs arcs) (guardRow b) (positive b) u = some (positive 6) := by
  unfold Borrowed.read
  rw [kept_guard h6 h7,old_rows_exact simple]
  change List.find? (fun y => Borrowed.stable
    (GuardImplicationTable.build (pinned (base vs arcs) (positive 3))) (targetList vs) (guardRow b) (positive b)
      (u,y)) [positive 6,positive 7] = _
  apply List.find?_cons_of_pos
  rw [stability_agrees]
  exact filler_stable simple b u

private theorem filler_outputs_actual {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {q : Plan}
    (used : q ∈ actualPlans vs arcs) {b : Nat} (row : target q = guardRow b) (h6 : b ≠ 6) (h7 : b ≠ 7) :
    ∀ a ∈ [q.2.1,q.2.2], a.2 = positive 6 := by
  obtain ⟨good,hit⟩ := actual_selected_witness used
  have choices := good.witness_selected
  rw [old_rows_exact simple] at choices
  obtain ⟨who,scope,_⟩ := List.mem_map.mp choices
  have listed := good.selected
  rw [old_rows_exact simple,row] at listed
  let known := filler_legal simple scope listed h6 h7
  rw [row] at hit
  obtain ⟨w,_,made⟩ := trace_first_drop known rfl hit
  have length : w.length = 2 := by
    by_contra no
    have closed : Borrowed.readWitness (oldPosition vs arcs) (guardRow b) (positive b) w = none := by
      simp [Borrowed.readWitness,no]
    change Borrowed.readWitness (oldPosition vs arcs) (guardRow b) (positive b) w = some q at made
    rw [closed] at made
    contradiction
  change Borrowed.readWitness (oldPosition vs arcs) (guardRow b) (positive b) w = some q at made
  simp [Borrowed.readWitness,length,filler_read simple h6 h7] at made
  subst q
  intro a ha
  rcases List.mem_pair.mp ha with rfl | rfl <;> rfl

private theorem actual_classes {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {q : Plan}
    (used : q ∈ actualPlans vs arcs) :
    (∃ i ∈ vs, q = recipe i) ∨ ∀ a ∈ [q.2.1,q.2.2], a.2 = positive 6 := by
  have sel := (actual_selected_witness used).1.selected
  rw [old_rows_exact simple] at sel
  rcases shape_of_target sel with ⟨i,hi,eq⟩ | ⟨b,eq,h6,h7⟩
  · exact Or.inl ⟨i,hi,actual_vertex_recipe_unique simple hi used eq⟩
  · exact Or.inr (filler_outputs_actual simple used eq h6 h7)

private theorem actual_output_positive {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {q : Plan}
    (used : q ∈ actualPlans vs arcs) {a : Move} (ha : a ∈ [q.2.1,q.2.2]) :
    ∃ x, a.2 = positive x := by
  have valid := (actual_selected_witness used).1
  have row := valid.selected
  rw [old_rows_exact simple] at row
  exact positive_target row (List.mem_filter.mp (valid.outputs a ha).1).1

private theorem filler_cannot_conflict_left {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {q r : Plan}
    (fill : ∀ a ∈ [q.2.1,q.2.2], a.2 = positive 6) (used : r ∈ actualPlans vs arcs) :
    Reachable.together (oracle vs arcs) q r = true := by
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro a ha b hb _
  obtain ⟨y,eq⟩ := actual_output_positive simple used hb
  rw [fill a ha,eq,pinSymm simple 6 y]
  exact safe6 simple y

private theorem filler_cannot_conflict_right {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) {q r : Plan}
    (used : q ∈ actualPlans vs arcs) (fill : ∀ a ∈ [r.2.1,r.2.2], a.2 = positive 6) :
    Reachable.together (oracle vs arcs) q r = true := by
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro a ha b hb _
  obtain ⟨x,eq⟩ := actual_output_positive simple used ha
  rw [eq,fill b hb]
  exact safe6 simple x

private theorem conflict_mem {o : PinOracle} {ps : List Plan} {e : ConflictKernel.Edge} :
    e ∈ conflicts o ps ↔ ∃ q ∈ ps, ∃ r ∈ ps, Reachable.together o q r = false ∧ (target q,target r) = e := by
  simp only [conflicts,List.mem_dedup,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨q,hq,r,⟨hr,bad⟩,eq⟩
    exact ⟨q,hq,r,hr,bad,eq⟩
  · rintro ⟨q,hq,r,hr,bad,eq⟩
    exact ⟨q,hq,r,⟨hr,bad⟩,eq⟩

theorem automatic_conflict_graph_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    (e : ConflictKernel.Edge) :
    e ∈ conflicts (oracle vs arcs) (actualPlans vs arcs) ↔
      e ∈ conflicts (oracle vs arcs) (recipeList vs) := by
  rw [conflict_mem,conflict_mem]
  constructor
  · rintro ⟨q,hq,r,hr,bad,eq⟩
    rcases actual_classes simple hq with ⟨i,hi,rfl⟩ | filler
    · rcases actual_classes simple hr with ⟨j,hj,rfl⟩ | other
      · exact ⟨_,List.mem_map_of_mem hi,_,List.mem_map_of_mem hj,bad,eq⟩
      · rw [filler_cannot_conflict_right simple hq other] at bad
        contradiction
    · rw [filler_cannot_conflict_left simple filler hr] at bad
      contradiction
  · rintro ⟨q,hq,r,hr,bad,eq⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,actual_proposes_recipe simple hi,_,actual_proposes_recipe simple hj,bad,eq⟩

theorem automatic_omission_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (picked : List Key) :
    ready (oracle vs arcs) (survivorsOf (actualPlans vs arcs) picked) = true ↔
      ready (oracle vs arcs) (survivorsOf (recipeList vs) picked) = true := by
  rw [ready_survivors_iff,ready_survivors_iff]
  exact ⟨fun good e used => good e ((automatic_conflict_graph_exact simple e).mpr used),
    fun good e used => good e ((automatic_conflict_graph_exact simple e).mp used)⟩

#print axioms prepared_rows_exact
#print axioms every_prescribed_recipe_valid
#print axioms prescribed_pair_exact
#print axioms recipe_list_valid
#print axioms recipe_for_pivot_is_unique
#print axioms actual_proposes_recipe
#print axioms actual_vertex_recipe_unique
#print axioms automatic_conflict_graph_exact
#print axioms automatic_omission_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization
