import ResidualScopeExteriorPolarity

/-! Each failed binary fiber has an empty clause or a contradiction in one possible component. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents

open Cslib.Logic.PL Cslib.Complexity

abbrev Query := Polarity.Query
private abbrev Lit := Literal Nat
private abbrev Path (f : CNF Nat) := Relation.ReflTransGen f.Implies

def potential (q : Query) : CNF Nat := q.1.map (inner q.2)

def paired (reached : Clause Nat) (v : Nat) : Bool :=
  reached.contains (v,false) && reached.contains (v,true)

def region (q : Query) (reached : Clause Nat) : CNF Nat :=
  q.1.filter (fun row => !(inner q.2 row).isEmpty && (inner q.2 row).all (fun l => paired reached l.1))

def blockAt (q : Query) (graph : CNF Nat) (v : Nat) : Option (CNF Nat) :=
  let reached := TwoSAT.reach graph (v,true)
  let opposite := TwoSAT.reach graph (v,false)
  if reached.contains (v,false) && opposite.contains (v,true) then some (region q reached) else none

def emptyRows (q : Query) : List (CNF Nat) :=
  (q.1.filter (fun row => (inner q.2 row).isEmpty)).map (fun row => [row])

def parts (q : Query) : List (CNF Nat) :=
  let graph := potential q
  (emptyRows q ++ graph.distinctVars.filterMap (blockAt q graph)).dedup

theorem parts_count (q : Query) : (parts q).length ≤ q.1.length + (potential q).numVars := by
  unfold parts
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_append,emptyRows,List.length_map,← CNF.length_distinctVars]
  exact Nat.add_le_add (List.length_filter_le ..) (List.length_filterMap_le ..)

theorem part_subset {q : Query} {g : CNF Nat} (seen : g ∈ parts q) : g ⊆ q.1 := by
  have selected := List.mem_append.mp (List.mem_dedup.mp seen)
  rcases selected with one | block
  · obtain ⟨r,marked,rfl⟩ := List.mem_map.mp one
    intro row hit
    obtain rfl := List.mem_singleton.mp hit
    exact (List.mem_filter.mp marked).1
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp block
    let reached := TwoSAT.reach (potential q) (v,true)
    let opposite := TwoSAT.reach (potential q) (v,false)
    change (if reached.contains (v,false) && opposite.contains (v,true) then
      some (region q reached) else none) = some g at found
    split at found
    · obtain rfl := Option.some.inj found
      exact List.filter_sublist.subset
    · contradiction

private theorem fiber_subset {f g : CNF Nat} {s : List Nat} {a : Nat → Bool} (sub : f ⊆ g) :
    Polarity.fiber f s a ⊆ Polarity.fiber g s a := by
  intro c hc
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hc
  obtain ⟨orig,keep⟩ := List.mem_filter.mp used
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨sub orig,keep⟩,rfl⟩

private theorem fiber_in_potential (q : Query) (a : Nat → Bool) :
    Polarity.fiber q.1 q.2 a ⊆ potential q := by
  intro r used
  obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
  exact List.mem_map.mpr ⟨c,(List.mem_filter.mp seen).1,rfl⟩

private theorem path_mono {f g : CNF Nat} (sub : f ⊆ g) {x y : Lit} (p : Path f x y) : Path g x y :=
  Relation.ReflTransGen.mono (fun _ _ step => step.mono sub) _ _ p

private theorem path_endpoint {f : CNF Nat} {x y : Lit} (different : x ≠ y) (p : Path f x y) : y.1 ∈ f.vars := by
  cases p with
  | refl => exact (different rfl).elim
  | tail _ edge =>
    obtain ⟨c,hc,_,marked,_⟩ := edge
    exact CNF.mem_vars.mpr ⟨c,hc,y.2,marked⟩

private theorem keep_path {f graph localF : CNF Nat} (sub : f ⊆ graph) {root l t : Lit}
    (keep : ∀ x y : Lit, (Path graph root x ∧ Path graph x root) →
      (Path graph root y ∧ Path graph y root) → f.Implies x y → localF.Implies x y)
    (start : Path graph root l) (path : Path f l t) : Path graph t root → Path localF l t := by
  induction path with
  | refl => exact fun _ => .refl
  | tail pre arc ih =>
    intro back
    have large := arc.mono sub
    have head := start.trans (path_mono sub pre)
    have returns := (Relation.ReflTransGen.single large).trans back
    exact (ih returns).tail (keep _ _ ⟨head,returns⟩ ⟨head.tail large,back⟩ arc)

private theorem paired_of_cycle {graph : CNF Nat} {v : Nat} (live : v ∈ graph.vars)
    (cross : Path graph (v,true) (v,false)) {l : Lit}
    (forward : Path graph (v,true) l) (back : Path graph l (v,true)) :
      paired (TwoSAT.reach graph (v,true)) l.1 = true := by
  have flip : Path graph (v,false) l.negate := CNF.reach_negate back
  have out := (TwoSAT.mem_reach_iff (ℓ₀ := (v,true)) live l).mpr forward
  have other := (TwoSAT.mem_reach_iff (ℓ₀ := (v,true)) live l.negate).mpr (cross.trans flip)
  rw [paired,Bool.and_eq_true,List.contains_iff_mem,List.contains_iff_mem]
  obtain ⟨w,b⟩ := l
  cases b
  · exact ⟨out,other⟩
  · exact ⟨other,out⟩

theorem paired_iff_mutual {graph : CNF Nat} {v : Nat} (live : v ∈ graph.vars)
    (across : Path graph (v,true) (v,false)) (back : Path graph (v,false) (v,true)) (l : Literal Nat) :
    paired (TwoSAT.reach graph (v,true)) l.1 = true ↔ Path graph (v,true) l ∧ Path graph l (v,true) := by
  constructor
  · intro marked
    rw [paired,Bool.and_eq_true,List.contains_iff_mem,List.contains_iff_mem] at marked
    have both : l ∈ TwoSAT.reach graph (v,true) ∧ l.negate ∈ TwoSAT.reach graph (v,true) := by
      rcases l with ⟨w,b⟩
      cases b
      · exact ⟨marked.1,marked.2⟩
      · exact ⟨marked.2,marked.1⟩
    have there := (TwoSAT.mem_reach_iff (ℓ₀ := (v,true)) live l).mp both.1
    have flip := (TwoSAT.mem_reach_iff (ℓ₀ := (v,true)) live l.negate).mp both.2
    have returnPath : Path graph l (v,false) := by
      rcases l with ⟨w,b⟩
      cases b <;> exact CNF.reach_negate flip
    exact ⟨there,returnPath.trans back⟩
  · rintro ⟨there,returns⟩
    exact paired_of_cycle live across there returns

private theorem region_keeps_arc {q : Query} {v : Nat} (live : v ∈ (potential q).vars)
    (cross : Path (potential q) (v,true) (v,false)) (a : Nat → Bool) {x y : Lit}
    (atX : Path (potential q) (v,true) x ∧ Path (potential q) x (v,true))
    (atY : Path (potential q) (v,true) y ∧ Path (potential q) y (v,true))
    (arc : (Polarity.fiber q.1 q.2 a).Implies x y) :
    (Polarity.fiber (region q (TwoSAT.reach (potential q) (v,true))) q.2 a).Implies x y := by
  obtain ⟨c,hc,xIn,yIn,limits⟩ := arc
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hc
  have present : r ∈ region q (TwoSAT.reach (potential q) (v,true)) := by
    apply List.mem_filter.mpr
    refine ⟨(List.mem_filter.mp used).1,?_⟩
    rw [Bool.and_eq_true]
    constructor
    · have nonempty : inner q.2 r ≠ [] := fun e => by simp [e] at xIn
      simp [nonempty]
    · apply List.all_eq_true.mpr
      intro l member
      rcases limits l member with rfl | rfl
      · exact paired_of_cycle (l := x) live cross atX.1 atX.2
      · exact paired_of_cycle live cross atY.1 atY.2
  have remaining : r ∈ (region q (TwoSAT.reach (potential q) (v,true))).filter
      (fun row => !((outer q.2 row).eval a)) := List.mem_filter.mpr ⟨present,(List.mem_filter.mp used).2⟩
  exact ⟨inner q.2 r,List.mem_map.mpr ⟨r,remaining,rfl⟩,xIn,yIn,limits⟩

private theorem cycle_part {q : Query} (a : Nat → Bool) (v : Nat)
    (there : Path (Polarity.fiber q.1 q.2 a) (v,true) (v,false))
    (back : Path (Polarity.fiber q.1 q.2 a) (v,false) (v,true)) :
    ∃ g ∈ parts q, ¬ (Polarity.fiber g q.2 a).Satisfiable := by
  let graph := potential q
  let reached := TwoSAT.reach graph (v,true)
  let opposite := TwoSAT.reach graph (v,false)
  let g := region q reached
  have sub := fiber_in_potential q a
  have cross := path_mono sub there
  have returns := path_mono sub back
  have live : v ∈ graph.vars := path_endpoint (by simp) cross
  have seed := CNF.mem_distinctVars.mpr live
  have yes : reached.contains (v,false) = true :=
    List.contains_iff_mem.mpr ((TwoSAT.mem_reach_iff (ℓ₀ := (v,true)) live _).mpr cross)
  have other : opposite.contains (v,true) = true :=
    List.contains_iff_mem.mpr ((TwoSAT.mem_reach_iff (ℓ₀ := (v,false)) live _).mpr returns)
  have fixed : blockAt q graph v = some g := by
    change (if reached.contains (v,false) && opposite.contains (v,true) then
      some (region q reached) else none) = some g
    simp only [yes,other,Bool.and_self,ite_true,g]
  have used : g ∈ parts q := List.mem_dedup.mpr
    (List.mem_append_right _ (List.mem_filterMap.mpr ⟨v,seed,fixed⟩))
  have keep : ∀ x y : Lit, (Path graph (v,true) x ∧ Path graph x (v,true)) →
      (Path graph (v,true) y ∧ Path graph y (v,true)) →
      (Polarity.fiber q.1 q.2 a).Implies x y → (Polarity.fiber g q.2 a).Implies x y :=
    fun _ _ ix iy e => region_keeps_arc live cross a ix iy e
  have first := keep_path sub keep .refl there returns
  have second := keep_path sub keep cross back .refl
  exact ⟨g,used,CNF.not_satisfiable_of_reach (ℓ := (v,true)) first second⟩

theorem failure_iff_parts {q : Query} (narrow : Polarity.binaryInside q.1 q.2 = true) (a : Nat → Bool) :
    Fails q.1 q.2 a ↔ ∃ g ∈ parts q, Fails g q.2 a := by
  constructor
  · intro bad
    have emptyModel : ¬ (Polarity.fiber q.1 q.2 a).Satisfiable := by
      rintro ⟨x,sat⟩
      rw [Polarity.fiber_eval,bad x] at sat
      contradiction
    rcases (CNF.not_satisfiable_iff_of_width_le_two (Polarity.fiber_binary narrow a)).mp emptyModel with
      nil | ⟨v,left,right⟩
    · obtain ⟨r,used,isEmpty⟩ := List.mem_map.mp nil
      have selected : ([r] : CNF Nat) ∈ emptyRows q := List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨(List.mem_filter.mp used).1,by simp [isEmpty]⟩,rfl⟩
      refine ⟨[r],List.mem_dedup.mpr (List.mem_append_left _ selected),?_⟩
      intro x
      have clear : (outer q.2 r).eval a = false := by simpa using (List.mem_filter.mp used).2
      simp [CNF.eval_cons,eval_blend,isEmpty,clear]
    · obtain ⟨g,used,none⟩ := cycle_part a v left right
      refine ⟨g,used,fun x => Bool.eq_false_of_not_eq_true ?_⟩
      intro yes
      exact none ⟨x,(Polarity.fiber_eval g q.2 a x).trans yes⟩
  · rintro ⟨g,used,bad⟩ x
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have good : g.eval (blend q.2 x a) = true := (CNF.eval_eq_true_iff ..).mpr (fun r seen =>
      (CNF.eval_eq_true_iff ..).mp yes r (part_subset used seen))
    rw [bad x] at good
    contradiction

theorem universal_iff_parts {q : Query} (narrow : Polarity.binaryInside q.1 q.2 = true) :
    Universal q.1 q.2 ↔ ∀ g ∈ parts q, Universal g q.2 := by
  constructor
  · intro cover g selected a
    obtain ⟨x,yes⟩ := cover a
    exact ⟨x,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (part_subset selected hr))⟩
  · intro localCovers a
    classical
    by_contra! no
    have bad : Fails q.1 q.2 a := fun x => Bool.eq_false_of_not_eq_true (no x)
    obtain ⟨g,used,reject⟩ := (failure_iff_parts narrow a).mp bad
    obtain ⟨x,yes⟩ := localCovers g used a
    rw [reject x] at yes
    contradiction

end CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents
