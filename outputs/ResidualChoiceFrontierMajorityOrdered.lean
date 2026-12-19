import ResidualChoiceFrontierMajorityOrderedLocal

/-! Recognize arbitrary coordinatewise majorities with the existing binary sweep. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered

open Ties (Point active admissible word firstRule firstPair pair_eval original_eval at_pair)

def fits (rs : List Point) (i j : Nat) : Bool :=
  let p := pairTriples (orientation i) (orientation j)
  rs.contains p.1 && rs.contains p.2.1 && rs.contains p.2.2

theorem fits_iff (rs : List Point) (i j : Nat) : fits rs i j = true ↔ Compatible rs i j := by
  simp [fits,Compatible,AllIn,and_assoc]

def indices : List Nat := List.range 6

def alignments (rs : List Point) : List (Nat × Nat) :=
  indices.flatMap fun i => (indices.filter (fits rs i)).map fun j => (i,j)

theorem mem_alignments {rs : List Point} {i j : Nat} :
    (i,j) ∈ alignments rs ↔ i < 6 ∧ j < 6 ∧ Compatible rs i j := by
  simp [alignments,indices,fits_iff,and_assoc]

def diagonal : List (Nat × Nat) := indices.map fun i => (i,i)

def links (rs : List Point) : List (Nat × Nat) :=
  if (alignments rs).isEmpty then diagonal else alignments rs

private theorem empty_matches (rs : List Point) :
    (alignments rs).isEmpty = true ↔ ¬ MatchExists rs := by
  constructor
  · intro empty
    rintro ⟨i,hi,j,hj,good⟩
    have found := mem_alignments.mpr ⟨hi,hj,good⟩
    rw [List.isEmpty_iff.mp empty] at found
    contradiction
  · intro none
    apply List.isEmpty_iff.mpr
    by_contra h
    obtain ⟨⟨i,j⟩,found⟩ := List.exists_mem_of_ne_nil (l := alignments rs) h
    obtain ⟨hi,hj,aligned⟩ := mem_alignments.mp found
    exact none ⟨i,hi,j,hj,aligned⟩

theorem mem_links {rs : List Point} {i j : Nat} :
    (i,j) ∈ links rs ↔ i < 6 ∧ j < 6 ∧ (MatchExists rs → Compatible rs i j) ∧
      (¬ MatchExists rs → i = j) := by
  classical
  by_cases existsMatch : MatchExists rs
  · have present : (alignments rs).isEmpty ≠ true := fun h => ((empty_matches rs).mp h) existsMatch
    simp [links,present,mem_alignments,existsMatch]
  · have empty := (empty_matches rs).mpr existsMatch
    simp only [links,empty,↓reduceIte,diagonal,List.mem_map,indices,List.mem_range,Prod.mk.injEq,
      existsMatch,false_implies,true_and,not_false_eq_true]
    constructor
    · rintro ⟨k,hk,rfl,rfl⟩
      exact ⟨hk,hk,fun _ => rfl⟩
    · rintro ⟨hi,_,eq⟩
      exact ⟨i,hi,rfl,eq trivial⟩

theorem links_cover_left (rs : List Point) {i : Nat} (hi : i < 6) :
    ∃ j < 6,(i,j) ∈ links rs := by
  classical
  by_cases hm : MatchExists rs
  · obtain ⟨j,hj,found⟩ := compatible_covers_left hm hi
    exact ⟨j,hj,mem_links.mpr ⟨hi,hj,fun _ => found,fun h => (h hm).elim⟩⟩
  · exact ⟨i,hi,mem_links.mpr ⟨hi,hi,fun h => (hm h).elim,fun _ => rfl⟩⟩

theorem links_cover_right (rs : List Point) {j : Nat} (hj : j < 6) :
    ∃ i < 6,(i,j) ∈ links rs := by
  classical
  by_cases hm : MatchExists rs
  · obtain ⟨i,hi,found⟩ := compatible_covers_right hm hj
    exact ⟨i,hi,mem_links.mpr ⟨hi,hj,fun _ => found,fun h => (h hm).elim⟩⟩
  · exact ⟨j,hj,mem_links.mpr ⟨hj,hj,fun h => (hm h).elim,fun _ => rfl⟩⟩

theorem links_length_le (rs : List Point) : (links rs).length ≤ 36 := by
  have size : indices.length = 6 := by decide
  have each (is : List Nat) :
      (is.flatMap fun i => (indices.filter (fits rs i)).map fun j => (i,j)).length ≤ 6*is.length := by
    induction is with
    | nil => simp
    | cons i rest ih =>
      have count := List.length_filter_le (fits rs i) indices
      rw [size] at count
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
      omega
  have aligned : (alignments rs).length ≤ 36 := by
    simpa only [alignments,size] using each indices
  by_cases noAlignment : (alignments rs).isEmpty = true
  · simp [links,noAlignment,diagonal,size]
  · simpa [links,noAlignment] using aligned

theorem preserved_iff_links (op : Operations) (u v : Nat) (rs : List Point) :
    preserved op u v rs ↔ ∀ i j,(i,j) ∈ links rs →
      (call (op.apply u) (orientation i),call (op.apply v) (orientation j)) ∈ admissible rs := by
  constructor
  · intro h i j link
    obtain ⟨hi,hj,matched,_⟩ := mem_links.mp link
    obtain ⟨leftOK,rightOK⟩ := preserved_permissions h hi hj
    refine (admissible_cases _ _).mpr ⟨leftOK,rightOK,fun hm => ?_⟩
    exact h (pairTriples (orientation i) (orientation j)) (matched hm)
  · intro all p hp
    cases dl : distinct (left p) <;> cases dr : distinct (right p)
    · simpa only [majority_on_repeat op u dl,majority_on_repeat op v dr] using repeated_pair hp dl dr
    · obtain ⟨i,_,link⟩ := links_cover_right rs (index_small (right p))
      have onRight := ((admissible_cases _ _).mp (all i _ link)).2.1 p hp dl dr
      simpa only [orientation_index dr,majority_on_repeat op u dl] using onRight
    · obtain ⟨j,_,link⟩ := links_cover_left rs (index_small (left p))
      have onLeft := ((admissible_cases _ _).mp (all _ j link)).1 p hp dl dr
      simpa only [orientation_index dl,majority_on_repeat op v dr] using onLeft
    · have matched := compatible_of_two_distinct hp dl dr
      have hm : MatchExists rs := ⟨_,index_small _,_,index_small _,matched⟩
      have link := mem_links.mpr ⟨index_small _,index_small _,fun _ => matched,fun h => (h hm).elim⟩
      have onBoth := ((admissible_cases _ _).mp (all _ _ link)).2.2 hm
      simpa only [orientation_index dl,orientation_index dr] using onBoth

def slot (v i : Nat) : Nat := 6*v+i

def fromAssignment (k : Assignment) : Operations where
  apply v x y z :=
    if distinct (x,y,z) then k (slot v (index (x,y,z))) else repeated (x,y,z)
  left := by
    intro v x y
    simp [distinct,repeated,call,Ties.chooseTie]
  middle := by
    intro v x y
    simp [distinct,repeated,call,Ties.chooseTie]
  right := by
    intro v x y
    by_cases h : x = y <;> simp [distinct,repeated,call,Ties.chooseTie,h]

theorem fromAssignment_read (k : Assignment) (v : Nat) {i : Nat} (small : i < 6) :
    call ((fromAssignment k).apply v) (orientation i) = k (slot v i) := by
  change (if distinct (orientation i) then k (slot v (index (orientation i))) else _) = _
  rw [ite_eq_left (orientation_distinct small),index_orientation small]

def toAssignment (op : Operations) : Assignment :=
  fun n => call (op.apply (n/6)) (orientation (n%6))

theorem toAssignment_read (op : Operations) (v : Nat) {i : Nat} (small : i < 6) :
    toAssignment op (slot v i) = call (op.apply v) (orientation i) := by
  have owner : (slot v i)/6 = v := by unfold slot; omega
  have tag : (slot v i)%6 = i := by unfold slot; omega
  simp [toAssignment,owner,tag]

def emit (u v : Nat) (rs : List Point) : Network :=
  let rows := (admissible rs).map word
  (links rs).map fun p => ([slot u p.1,slot v p.2],rows)

theorem table_preserved_iff {t : Table} {u v : Nat} (cols : t.1 = [u,v]) (diff : u ≠ v)
    (op : Operations) : TableClosedBy op t ↔ preserved op u v (active t) := by
  constructor
  · intro h p used
    let extend (a : Point) (x : Nat) : Value := if x = u then a.1 else a.2
    have read (p : Point) : (extend p u,extend p v) = p := at_pair diff p
    have good (p : Point) (hp : p ∈ active t) : eval t (extend p) = true :=
      (original_eval cols _).mpr ((read p).symm ▸ hp)
    have found := (original_eval cols _).mp (h (extend p.1) (extend p.2.1) (extend p.2.2)
      (good _ used.1) (good _ used.2.1) (good _ used.2.2))
    have rl (p : Point) : extend p u = p.1 := congrArg Prod.fst (read p)
    have rr (p : Point) : extend p v = p.2 := congrArg Prod.snd (read p)
    simpa only [combineBy,rl,rr,call,left,right] using found
  · intro h a b c ha hb hc
    have found := h ((a u,a v),(b u,b v),(c u,c v))
      ⟨(original_eval cols _).mp ha,(original_eval cols _).mp hb,(original_eval cols _).mp hc⟩
    exact (original_eval cols _).mpr found

theorem emit_reads (u v : Nat) (rs : List Point) (k : Assignment) :
    Holds (emit u v rs) k ↔ ∀ i j,(i,j) ∈ links rs →
      (k (slot u i),k (slot v j)) ∈ admissible rs := by
  constructor
  · intro good i j used
    exact (pair_eval _ _ _ _).mp (good _ (List.mem_map_of_mem used))
  · intro good t used
    obtain ⟨⟨i,j⟩,listed,rfl⟩ := List.mem_map.mp used
    exact (pair_eval _ _ _ _).mpr (good i j listed)

theorem emit_exact (u v : Nat) (rs : List Point) (k : Assignment) :
    Holds (emit u v rs) k ↔ preserved (fromAssignment k) u v rs := by
  rw [emit_reads,preserved_iff_links]
  constructor <;> intro h i j used
  · obtain ⟨hi,hj,_,_⟩ := mem_links.mp used
    simpa only [fromAssignment_read k u hi,fromAssignment_read k v hj] using h i j used
  · obtain ⟨hi,hj,_,_⟩ := mem_links.mp used
    simpa only [fromAssignment_read k u hi,fromAssignment_read k v hj] using h i j used

theorem preserves_emit {u v : Nat} {rs : List Point} {op : Operations}
    (h : preserved op u v rs) : Holds (emit u v rs) (toAssignment op) := by
  rw [emit_reads]
  intro i j used
  obtain ⟨hi,hj,_,_⟩ := mem_links.mp used
  rw [toAssignment_read op u hi,toAssignment_read op v hj]
  exact (preserved_iff_links ..).mp h i j used

theorem emit_closed {u v : Nat} {rs : List Point} (sub : rs.Sublist Ties.grid) :
    ∀ t ∈ emit u v rs,TableClosedBy firstRule t := by
  intro t used
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp used
  intro a b c ha hb hc
  exact (pair_eval _ _ _ _).mpr
    ((Ties.checked_iff ..).mp (Ties.admissible_closed sub)
      _ ((pair_eval _ _ _ _).mp ha) _ ((pair_eval _ _ _ _).mp hb) _ ((pair_eval _ _ _ _).mp hc))

def constraints (t : Table) : Network :=
  match t.1 with
  | [u,v] => if u == v then [] else emit u v (active t)
  | _ => []

def carrier (ts : Network) : Network := ts.flatMap constraints

theorem constraints_closed (t : Table) : ∀ q ∈ constraints t,TableClosedBy firstRule q := by
  rcases hs : t.1 with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simp [constraints,hs]
  · simp [constraints,hs]
  · by_cases same : u = v
    · simp [constraints,hs,same]
    · simpa [constraints,hs,same] using (emit_closed (u := u) (v := v)
        (rs := active t) (List.filter_sublist ..))
  · simp [constraints,hs]

theorem constraints_factor_budget (t : Table) : (constraints t).length ≤ 36 := by
  rcases hs : t.1 with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simp [constraints,hs]
  · simp [constraints,hs]
  · by_cases same : u = v
    · simp [constraints,hs,same]
    · simpa [constraints,hs,same,emit] using links_length_le (active t)
  · simp [constraints,hs]

theorem carrier_factor_budget (ts : Network) : (carrier ts).length ≤ 36*ts.length := by
  induction ts with
  | nil => simp [carrier]
  | cons t ts ih =>
    have single := constraints_factor_budget t
    change ((constraints t) ++ carrier ts).length ≤ 36*(ts.length+1)
    rw [List.length_append,Nat.mul_succ]
    omega

theorem constraints_exact {t : Table} (rank : t.1.length ≤ 2) (k : Assignment) :
    Holds (constraints t) k ↔ TableClosedBy (fromAssignment k) t := by
  have one (v : Nat) (h : ∀ x ∈ t.1,x = v) : TableClosedBy (fromAssignment k) t :=
    Ties.mono_scope_closed v h (fun a b c => majority_conservative (fromAssignment k) v (a v,b v,c v))
  rcases hs : t.1 with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simp [constraints,hs,Holds,one 0 (by simp [hs])]
  · simp [constraints,hs,Holds,one u (by simp [hs])]
  · by_cases same : u = v
    · simp [constraints,hs,Holds,same,one u (by simp [hs,same])]
    · simp only [constraints,hs,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,↓reduceIte]
      exact (emit_exact u v (active t) k).trans (table_preserved_iff hs same (fromAssignment k)).symm
  · rw [hs] at rank
    simp at rank

theorem preserves_constraints {t : Table} {op : Operations} (closed : TableClosedBy op t) :
    Holds (constraints t) (toAssignment op) := by
  rcases hs : t.1 with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simp [constraints,hs,Holds]
  · simp [constraints,hs,Holds]
  · by_cases same : u = v
    · simp [constraints,hs,same,Holds]
    · simp only [constraints,hs,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,↓reduceIte]
      exact preserves_emit ((table_preserved_iff hs same op).mp closed)
  · simp [constraints,hs,Holds]

theorem carrier_exact {ts : Network} (rank : ∀ t ∈ ts,t.1.length ≤ 2) :
    Sat (carrier ts) ↔ ∃ op : Operations,∀ t ∈ ts,TableClosedBy op t := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨fromAssignment k,fun t ht => (constraints_exact (rank t ht) k).mp ?_⟩
    exact fun q hq => h q (List.mem_flatMap.mpr ⟨t,ht,hq⟩)
  · rintro ⟨op,h⟩
    refine ⟨toAssignment op,fun q hq => ?_⟩
    obtain ⟨t,ht,localRows⟩ := List.mem_flatMap.mp hq
    exact preserves_constraints (h t ht) q localRows

def recognizes (ts : Network) : Bool := BlockSummary.check (sweep (carrier ts)) [] []

theorem recognizes_exact {ts : Network} (rank : ∀ t ∈ ts,t.1.length ≤ 2) :
    recognizes ts = true ↔ ∃ op : Operations,∀ t ∈ ts,TableClosedBy op t :=
  (finish_exact_by (op := firstRule) (fun _ ht => by
    obtain ⟨t,_,fromT⟩ := List.mem_flatMap.mp ht
    exact constraints_closed t _ fromT)).trans (carrier_exact rank)

def decideOrdered (ts : Network) : Option Bool :=
  if (ts.all fun t => decide (t.1.length ≤ 2)) && recognizes ts then
    some (BlockSummary.check (sweep ts) [] [])
  else none

theorem decideOrdered_total {ts : Network} :
    (∃ b,decideOrdered ts = some b) ↔
      (∀ t ∈ ts,t.1.length ≤ 2) ∧ ∃ op : Operations,∀ t ∈ ts,TableClosedBy op t := by
  have rank : (ts.all fun t => decide (t.1.length ≤ 2)) = true ↔ ∀ t ∈ ts,t.1.length ≤ 2 :=
    by simp [List.all_eq_true]
  by_cases small : ∀ t ∈ ts,t.1.length ≤ 2
  · rw [and_iff_right small,← recognizes_exact small]
    cases h : recognizes ts <;> simp [decideOrdered,rank.mpr small,h]
  · have large := mt rank.mp small
    constructor
    · simp [decideOrdered,large]
    · exact fun h => (small h.1).elim

theorem decideOrdered_exact {ts : Network} {b : Bool} (hit : decideOrdered ts = some b) :
    b = true ↔ Sat ts := by
  obtain ⟨rank,op,closed⟩ := decideOrdered_total.mp ⟨b,hit⟩
  have narrow : (ts.all fun t => decide (t.1.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun t ht => decide_eq_true (rank t ht))
  have fitted := (recognizes_exact rank).mpr ⟨op,closed⟩
  have answer : BlockSummary.check (sweep ts) [] [] = b := by
    simpa [decideOrdered,narrow,fitted] using hit
  rw [← answer]
  exact finish_exact_by closed

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered
