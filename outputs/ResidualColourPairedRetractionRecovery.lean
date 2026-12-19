import ResidualColourPairedRetractionPieces

namespace CanonicalResidual.ColourApexFold.PairedRetraction.Regularized

open CrownSideRegularize (build built_scoped mapped mapped_live root outer root_root root_outer outer_outer joined_symm
  deficit_positive target)
open CrownSideRegularize renaming name -> siteName
open CrownSideRepair (boundary)
open TwoPortProjection.Discovery (component)

set_option maxHeartbeats 1150000

def orderedPorts (u v : Nat) : Edge := if u ≤ v then (u,v) else (v,u)

def pairFor (v : Nat) : Edge := orderedPorts (siteName (root v false)) (siteName (root v true))

theorem ordered_comm (u v : Nat) : orderedPorts u v = orderedPorts v u := by
  rcases lt_trichotomy u v with lt | rfl | gt
  · simp [orderedPorts,lt.le,Nat.not_le.mpr lt]
  · rfl
  · simp [orderedPorts,gt.le,Nat.not_le.mpr gt]

theorem roots_distinct (v : Nat) : siteName (root v false) ≠ siteName (root v true) := by
  intro same
  exact Bool.false_ne_true (congrArg (fun s : CrownSideRegularize.Site => s.2.2.2.1) (CrownSideRegularize.name_injective same))

theorem pair_covers {v x : Nat} : covers (pairFor v) x = true ↔ ∃ b,x = siteName (root v b) := by
  rw [covers_exact]
  let f := siteName (root v false)
  let t := siteName (root v true)
  change x = (orderedPorts f t).1 ∨ x = (orderedPorts f t).2 ↔ ∃ b,x = siteName (root v b)
  have eq : (x = f ∨ x = t) ↔ ∃ b,x = siteName (root v b) :=
    ⟨fun H => H.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩),fun ⟨b,eq⟩ => by cases b <;> tauto⟩
  by_cases ordered : f ≤ t
  · exact (by simpa only [orderedPorts,ite_eq_left ordered] using eq)
  · simpa only [orderedPorts,ite_eq_right ordered,or_comm] using eq

private theorem count_eq {s t : List Nat} (uniqueS : s.Nodup) (uniqueT : t.Nodup) (same : ∀ x,x ∈ s ↔ x ∈ t) :
    s.length = t.length := Nat.le_antisymm (uniqueS.length_le_of_subset fun x h => (same x).mp h)
      (uniqueT.length_le_of_subset fun x h => (same x).mpr h)

private theorem at_pair {xs : List Nat} {u v : Nat} (unique : xs.Nodup) (apart : u ≠ v)
    (same : ∀ x,x ∈ xs ↔ x ∈ [u,v]) : twoPorts xs = [orderedPorts u v] := by
  have size : xs.length = 2 := count_eq unique (by simp [apart]) same
  obtain ⟨a,b,rfl⟩ : ∃ a b,xs = [a,b] := by
    cases xs with
    | nil => contradiction
    | cons a rest =>
      cases rest with
      | nil => simp at size
      | cons b more =>
        have h : more = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
        exact ⟨a,b,by rw [h]⟩
  have first : a = u ∨ a = v := List.mem_pair.mp ((same a).mp (List.mem_cons_self ..))
  have second : b = u ∨ b = v := List.mem_pair.mp ((same b).mp (List.mem_cons_of_mem _ List.mem_cons_self))
  have ab : a ≠ b := by simpa using unique
  by_cases au : a = u
  · have bv := second.resolve_left (fun bu => ab (au.trans bu.symm))
    subst a
    subst b
    rfl
  · have av := first.resolve_left au
    have bu := second.resolve_right (fun bv => ab (av.trans bv.symm))
    rw [av,bu]
    change [orderedPorts v u] = [orderedPorts u v]
    rw [ordered_comm v u]

private theorem at_singleton {xs : List Nat} {u : Nat} (unique : xs.Nodup)
    (same : ∀ x,x ∈ xs ↔ x ∈ [u]) : twoPorts xs = [] := by
  have size : xs.length = 1 := count_eq unique (List.nodup_singleton _) same
  cases xs with
  | nil => rfl
  | cons a tail =>
    have shape : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
    simp [twoPorts,shape]

theorem ports_report {g : Graph} {r : List Nat} (layout : Layout g r) {p : Piece} (ok : p.Valid g r)
    {j : Nat} (hj : j < p.width g) (b : Bool) :
    memberPorts (quotient g r) (low g r) (mark g r (p.site b j)) =
      match p with | .chamber v _ => [pairFor v] | .ballast _ => [] := by
  let xs := (boundary (quotient g r) (component (low g r,mark g r (p.site b j)))).dedup
  have same (x : Nat) : x ∈ xs ↔ x ∈ p.ports := List.mem_dedup.trans (piece_boundary layout ok hj b)
  change twoPorts xs = _
  cases p with
  | chamber v k => exact at_pair (List.nodup_dedup _) (roots_distinct v) same
  | ballast v => exact at_singleton (List.nodup_dedup _) same

theorem discovery_exact {g : Graph} {r : List Nat} (layout : Layout g r) {e : Edge} :
    e ∈ discover (quotient g r,kept (quotient g r)) ↔ ∃ v ∈ r,e = pairFor v := by
  change e ∈ ((low g r).1.flatMap (memberPorts (quotient g r) (low g r))).dedup ↔ _
  rw [List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨s,live,inRows⟩
    obtain ⟨p,ok,b,j,hj,rfl⟩ := low_piece_cases layout live
    rw [ports_report layout ok hj b] at inRows
    cases p with
    | chamber v k => exact ⟨v,ok.1,List.mem_singleton.mp inRows⟩
    | ballast v => exact (List.not_mem_nil inRows).elim
  · rintro ⟨v,hv,rfl⟩
    have valid : (Piece.chamber v 0).Valid g r := ⟨hv,deficit_positive g v⟩
    have index : 0 < (Piece.chamber v 0).width g := by simp [Piece.width,target]
    refine ⟨mark g r ((Piece.chamber v 0).site false 0),piece_low layout valid index false,?_⟩
    rw [ports_report layout valid index false]
    exact List.mem_cons_self

abbrev request (g : Graph) (r : List Nat) : Input := (core g r,discover (quotient g r,kept (quotient g r)))

theorem pair_separated {g : Graph} {r : List Nat} (layout : Layout g r) : Separated (request g r).1 (request g r).2 := by
  have both (v : Nat) (hv : v ∈ r) (b : Bool) : siteName (root v b) ∈ (core g r).1 := by
    have good := mapped_kept layout (layout.contained hv) b
    simpa [core,induce,mapped,hv] using good
  constructor
  · intro e he
    obtain ⟨v,hv,rfl⟩ := (discovery_exact layout).mp he
    have a := both v hv false
    have b := both v hv true
    by_cases order : siteName (root v false) ≤ siteName (root v true)
    · exact ⟨by simpa [pairFor,orderedPorts,order] using a,by simpa [pairFor,orderedPorts,order] using b,
        by simpa [pairFor,orderedPorts,order] using roots_distinct v⟩
    · exact ⟨by simpa [pairFor,orderedPorts,order] using b,by simpa [pairFor,orderedPorts,order] using a,
        by simpa [pairFor,orderedPorts,order] using (roots_distinct v).symm⟩
  · intro e he f hf x sharedE sharedF
    obtain ⟨v,hv,rfl⟩ := (discovery_exact layout).mp he
    obtain ⟨w,hw,rfl⟩ := (discovery_exact layout).mp hf
    obtain ⟨b,left⟩ := pair_covers.mp sharedE
    obtain ⟨c,right⟩ := pair_covers.mp sharedF
    have eq : v = w := congrArg (fun s : CrownSideRegularize.Site => s.2.1)
      (CrownSideRegularize.name_injective (left.symm.trans right))
    rw [eq]

theorem pair_options {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (inside : v ∈ r) (b : Bool) :
    options (request g r).2 (siteName (root v b)) = pairFor v :=
  options_selected (pair_separated layout) ((discovery_exact layout).mpr ⟨v,inside,rfl⟩) (pair_covers.mpr ⟨b,rfl⟩)

theorem outer_options {g : Graph} {r : List Nat} (layout : Layout g r) (v : Nat) :
    options (request g r).2 (siteName (outer v)) = (siteName (outer v),siteName (outer v)) := by
  have right : (request g r).2.find? (fun e => covers e (siteName (outer v))) = none := by
    apply List.find?_eq_none.mpr
    intro e he yes
    obtain ⟨w,_,rfl⟩ := (discovery_exact layout).mp he
    obtain ⟨b,clash⟩ := pair_covers.mp yes
    have forbidden : (1 : Nat) = 0 := congrArg Prod.fst (CrownSideRegularize.name_injective clash)
    contradiction
  simp [options,right]

def image (g : Graph) (r : List Nat) (a : Nat → Bool) (v : Nat) : Nat :=
  select (request g r).2 a (siteName (mapped r false v))

theorem selection_coherent {g : Graph} {r : List Nat} (layout : Layout g r) (a : Nat → Bool) (v : Nat) (b : Bool) :
    select (request g r).2 a (siteName (mapped r b v)) = image g r a v := by
  by_cases inside : v ∈ r
  · simp only [image,mapped,ite_eq_left inside,select,pair_options layout inside]
  · simp [image,mapped,inside]

theorem image_source {g : Graph} {r : List Nat} (layout : Layout g r) (a : Nat → Bool) (v : Nat) :
    ∃ b,image g r a v = siteName (mapped r b v) := by
  by_cases inside : v ∈ r
  · unfold image
    simp only [mapped,ite_eq_left inside,select,pair_options layout inside]
    have coversPick (e : Edge) (b : Bool) : covers e (endpoint e b) = true :=
      covers_exact.mpr (by cases b <;> simp [endpoint])
    exact pair_covers.mp (coversPick _ _)
  · exact ⟨false,by simp [image,mapped,inside,select,outer_options layout,endpoint]⟩

theorem image_injective {g : Graph} {r : List Nat} (layout : Layout g r) (a : Nat → Bool) :
    Function.Injective (image g r a) := by
  intro u v same
  obtain ⟨b,bName⟩ := image_source layout a u
  obtain ⟨c,cName⟩ := image_source layout a v
  have id (v : Nat) (b : Bool) : (mapped r b v).2.1 = v := by by_cases h : v ∈ r <;> simp [mapped,h,root,outer]
  have eq := congrArg (fun s : CrownSideRegularize.Site => s.2.1)
    (CrownSideRegularize.name_injective (bName.symm.trans (same.trans cName)))
  rwa [id,id] at eq

theorem core_source {g : Graph} {r : List Nat} (layout : Layout g r) {v w : Nat} (hv : v ∈ g.1) (hw : w ∈ g.1)
    {b c : Bool} (edge : adjacent (core g r) (siteName (mapped r b v)) (siteName (mapped r c w)) = true) :
    adjacent g v w = true := by
  have old := (induced_adjacent (mapped_kept layout hv b) (mapped_kept layout hw c)).symm.trans edge
  rw [← mapped_mark layout hv b,← mapped_mark layout hw c] at old
  have joined := (quotient_adjacency (mapped_live hv b) (mapped_live hw c)).mp old
  by_cases insideV : v ∈ r <;> by_cases insideW : w ∈ r
  · rw [mapped,ite_eq_left insideV,mapped,ite_eq_left insideW] at joined
    exact (root_root.mp joined).2
  · rw [mapped,ite_eq_left insideV,mapped,ite_eq_right insideW] at joined
    exact root_outer.mp joined
  · rw [mapped,ite_eq_right insideV,mapped,ite_eq_left insideW,joined_symm g (outer v) (root w c)] at joined
    exact (adjacent_symm ..).trans (root_outer.mp joined)
  · rw [mapped,ite_eq_right insideV,mapped,ite_eq_right insideW] at joined
    exact outer_outer.mp joined

theorem core_same_copy {g : Graph} {r : List Nat} (layout : Layout g r) {v w : Nat} (hv : v ∈ g.1) (hw : w ∈ g.1)
    (b : Bool) (edge : adjacent g v w = true) :
    adjacent (core g r) (siteName (mapped r b v)) (siteName (mapped r b w)) = true :=
  (induced_adjacent (mapped_kept layout hv b) (mapped_kept layout hw b)).trans
    ((mapped_edges layout hv hw b).mpr edge)

theorem orientation_exists {g : Graph} {r : List Nat} (layout : Layout g r) : ∃ a,EdgePreserving (request g r) a := by
  classical
  let a (n : Nat) := decide (∃ v ∈ r,n = siteName (root v true))
  have falseAt (v : Nat) : a (siteName (root v false)) = false := by
    apply decide_eq_false
    rintro ⟨w,_,eq⟩
    exact Bool.false_ne_true (congrArg (fun s : CrownSideRegularize.Site => s.2.2.2.1)
      (CrownSideRegularize.name_injective eq))
  have trueAt (v : Nat) (inside : v ∈ r) : a (siteName (root v true)) = true := decide_eq_true ⟨v,inside,rfl⟩
  have imageFalse (v : Nat) : image g r a v = siteName (mapped r false v) := by
    by_cases inside : v ∈ r
    · simp only [image,mapped,ite_eq_left inside,select,pair_options layout inside,pairFor,orderedPorts]
      by_cases order : siteName (root v false) ≤ siteName (root v true)
      · simp [order,endpoint,falseAt]
      · simp [order,endpoint,trueAt v inside]
    · simp [image,mapped,inside,select,outer_options layout,endpoint]
  refine ⟨a,?_⟩
  intro e used
  obtain ⟨first,second⟩ := OnePortPeel.induced_scope (quotient g r) (kept (quotient g r)) e used
  obtain ⟨v,hv,b,nameV⟩ := (kept_names layout).mp first
  obtain ⟨w,hw,c,nameW⟩ := (kept_names layout).mp second
  have old : adjacent (core g r) (siteName (mapped r b v)) (siteName (mapped r c w)) = true := by
    rw [← nameV,← nameW]
    exact adjacent_iff.mpr (.inl used)
  rw [nameV,nameW,selection_coherent layout,selection_coherent layout,imageFalse,imageFalse]
  exact core_same_copy layout hv hw false (core_source layout hv hw old)

theorem strip_recovers_source {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (nonempty : v ∈ r) :
    ∃ code : Nat → Nat,Function.Injective code ∧ (∀ x,x ∈ (strip (build g r)).1 ↔ ∃ w ∈ g.1,x = code w) ∧
      (∀ a ∈ g.1,∀ b ∈ g.1,adjacent (strip (build g r)) (code a) (code b) = adjacent g a b) := by
  let req := request g r
  have separate := pair_separated layout
  have pairsNotEmpty : req.2 ≠ [] := List.ne_nil_of_mem ((discovery_exact layout).mpr ⟨v,nonempty,rfl⟩)
  have satisfiable := (solver_has_orientation req).mpr (orientation_exists layout)
  let chosen := (assignment req).contains
  let f := select req.2 chosen
  let code := image g r chosen
  let out := induce req.1 (fixed req.1 f)
  have shrink := selected_strict separate pairsNotEmpty chosen
  have close := selected_closed separate chosen
  have found : tryFold req = some out := by
    unfold tryFold
    rw [ite_eq_left satisfiable]
    change (if closes req.1 f && decide ((fixed req.1 f).length < req.1.1.length) then some out else none) = _
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨close,decide_eq_true shrink⟩)]
  have recovered : strip (build g r) = out := by
    unfold strip
    rw [OnePortPeel.induce_self (built_scoped g r)]
    change (tryFold req).getD req.1 = out
    rw [found]
    rfl
  have names (x : Nat) : x ∈ out.1 ↔ ∃ w ∈ g.1,x = code w := by
    constructor
    · intro hx
      obtain ⟨old,same⟩ := fixed_mem.mp hx
      obtain ⟨w,hw,b,eq⟩ := (kept_names layout).mp old
      exact ⟨w,hw,same.symm.trans (by rw [eq]; exact selection_coherent layout chosen w b)⟩
    · rintro ⟨w,hw,rfl⟩
      exact closes_exact.mp close _ (mapped_kept layout hw false)
  refine ⟨code,image_injective layout chosen,by simpa only [recovered] using names,?_⟩
  intro a ha b hb
  rw [recovered]
  apply Bool.eq_iff_iff.mpr
  have liveA := (names (code a)).mpr ⟨a,ha,rfl⟩
  have liveB := (names (code b)).mpr ⟨b,hb,rfl⟩
  constructor
  · intro edge
    have coreEdge := (induced_adjacent liveA liveB).symm.trans edge
    obtain ⟨i,eqA⟩ := image_source layout chosen a
    obtain ⟨j,eqB⟩ := image_source layout chosen b
    rw [show code a = _ from eqA,show code b = _ from eqB] at coreEdge
    exact core_source layout ha hb coreEdge
  · intro edge
    let x := siteName (mapped r false a)
    let y := siteName (mapped r false b)
    have coreEdge : adjacent req.1 x y = true := core_same_copy layout ha hb false edge
    have preserve (u v : Nat) (used : (u,v) ∈ req.1.2) : adjacent req.1 (f u) (f v) = true :=
      assignment_preserves (q := req) satisfiable (u,v) used
    have keepEdge : adjacent req.1 (f x) (f y) = true := by
      rcases adjacent_iff.mp coreEdge with direct | reverse
      · exact preserve x y direct
      · exact (adjacent_symm req.1 (f x) (f y)).trans (preserve y x reverse)
    exact (induced_adjacent (g := req.1) liveA liveB).trans keepEdge

theorem strip_recovers_count {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (nonempty : v ∈ r) :
    (strip (build g r)).1.length = g.1.dedup.length := by
  obtain ⟨code,injective,names,_⟩ := strip_recovers_source layout nonempty
  have same (x : Nat) : x ∈ (strip (build g r)).1 ↔ x ∈ g.1.dedup.map code := by
    simp only [names,List.mem_map,List.mem_dedup,eq_comm]
  simpa only [List.length_map] using count_eq (strip_unique _) ((List.nodup_dedup _).map injective) same

theorem strip_strictly_smaller {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (nonempty : v ∈ r) :
    (strip (build g r)).1.length < (build g r).1.length := by
  rw [strip_recovers_count layout nonempty]
  let keep := g.1.dedup.map (fun w => siteName (mapped r false w))
  let extra := siteName (root v true)
  have away : extra ∉ keep := by
    intro inKeep
    obtain ⟨w,_,eq⟩ := List.mem_map.mp inKeep
    have same := CrownSideRegularize.name_injective eq
    by_cases inside : w ∈ r
    · rw [mapped,ite_eq_left inside] at same
      exact Bool.false_ne_true (congrArg (fun s : CrownSideRegularize.Site => s.2.2.2.1) same)
    · rw [mapped,ite_eq_right inside] at same
      exact (by decide : (1 : Nat) ≠ 0) (congrArg Prod.fst same)
  have distinct : (extra :: keep).Nodup :=
    List.nodup_cons.mpr ⟨away,(List.nodup_dedup _).map (mapped_name_injective r false)⟩
  have embedded : extra :: keep ⊆ (build g r).1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact CrownSideRegularize.built_live.mpr ⟨_,CrownSideRegularize.root_live nonempty true,rfl⟩
    · obtain ⟨w,live,rfl⟩ := List.mem_map.mp hx
      exact CrownSideRegularize.built_live.mpr ⟨_,mapped_live (List.mem_dedup.mp live) false,rfl⟩
  have enough := distinct.length_le_of_subset embedded
  have step : g.1.dedup.length + 1 ≤ (build g r).1.length := by
    simpa only [List.length_cons,keep,List.length_map] using enough
  omega

end CanonicalResidual.ColourApexFold.PairedRetraction.Regularized
