import ResidualNAEQuadraticTwoSumMatchSides

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open RootDebit (symmetricBias)

set_option maxHeartbeats 1150000

def bucketTest (a b x y : Bool) : Bool := ((a == x) && (b == y)) || ((a == y) && (b == x))

def weights (es : List Coupling) (ps side : List Key) (a b : Bool) : List Int :=
  (0 :: ps.flatMap (fun p =>
    (ps.filter (fun q => (q != p) && bucketTest a b (side.contains p) (side.contains q))).map
      (bias es p))).eraseDups

def layouts (es : List Coupling) (ps side : List Key) : List Layout :=
  let aa := weights es ps side true true
  let bb := weights es ps side false false
  let cc := weights es ps side true false
  aa.flatMap fun a => bb.flatMap fun b => cc.map fun c => (side,(a,b,c))

private theorem zero_weight (es : List Coupling) (ps side : List Key) (a b : Bool) :
    0 ∈ weights es ps side a b := List.mem_eraseDups.mpr List.mem_cons_self

private theorem observed_weight {es : List Coupling} {ps side : List Key} {a b : Bool} {p q : Key}
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : q ≠ p)
    (bucket : bucketTest a b (side.contains p) (side.contains q) = true) :
    bias es p q ∈ weights es ps side a b :=
  List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,
    List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by
      have diff : (q != p) = true := by simpa using ne
      rw [diff,bucket]
      rfl⟩,rfl⟩⟩))

def retain (xs : List Int) (w : Int) : Int := if xs.contains w then w else 0

private theorem retained (xs : List Int) (w : Int) (zero : 0 ∈ xs) : retain xs w ∈ xs := by
  by_cases h : w ∈ xs <;> simp [retain,h,zero]

private theorem retains_old {xs : List Int} {w : Int} (h : w ∈ xs) : retain xs w = w := by
  simp [retain,h]

private theorem retained_rates {es : List Coupling} {ps side : List Key} {rs : Rates}
    {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) (ne : q ≠ p)
    (old : bias es p q = rate (side,rs) p q) :
    let aa := weights es ps side true true
    let bb := weights es ps side false false
    let cc := weights es ps side true false
    bias es p q = rate (side,(retain aa rs.1,retain bb rs.2.1,retain cc rs.2.2)) p q := by
  dsimp only
  unfold rate at old ⊢
  change bias es p q = (if side.contains p then
    if side.contains q then rs.1 else rs.2.2 else if side.contains q then rs.2.2 else rs.2.1) at old
  change bias es p q = (if side.contains p then
    if side.contains q then retain (weights es ps side true true) rs.1
      else retain (weights es ps side true false) rs.2.2
    else if side.contains q then retain (weights es ps side true false) rs.2.2
      else retain (weights es ps side false false) rs.2.1)
  cases px : side.contains p <;> cases qx : side.contains q <;>
    simp only [px,qx,Bool.false_eq_true,ite_false,ite_true] at old ⊢
  · have seen := observed_weight (es := es) (side := side) (a := false) (b := false) hp hq ne
        (by rw [px,qx]; decide)
    rw [old] at seen
    rw [retains_old seen,old]
  · have seen := observed_weight (es := es) (side := side) (a := true) (b := false) hp hq ne
        (by rw [px,qx]; decide)
    rw [old] at seen
    rw [retains_old seen,old]
  · have seen := observed_weight (es := es) (side := side) (a := true) (b := false) hp hq ne
        (by rw [px,qx]; decide)
    rw [old] at seen
    rw [retains_old seen,old]
  · have seen := observed_weight (es := es) (side := side) (a := true) (b := true) hp hq ne
        (by rw [px,qx]; decide)
    rw [old] at seen
    rw [retains_old seen,old]

theorem layouts_complete {es : List Coupling} {ps side : List Key} {rs : Rates}
    (h : DegreeOne es ps (side,rs)) : ∃ l ∈ layouts es ps side, DegreeOne es ps l := by
  let aa := weights es ps side true true
  let bb := weights es ps side false false
  let cc := weights es ps side true false
  let l := (side,(retain aa rs.1,retain bb rs.2.1,retain cc rs.2.2))
  refine ⟨l,List.mem_flatMap.mpr ⟨_,retained aa rs.1 (zero_weight ..),
    List.mem_flatMap.mpr ⟨_,retained bb rs.2.1 (zero_weight ..),
    List.mem_map.mpr ⟨_,retained cc rs.2.2 (zero_weight ..),rfl⟩⟩⟩,?_⟩
  intro p hp q hq r hr qp rp qOff rOff
  exact h p hp q hq r hr qp rp (fun old => qOff (retained_rates hp hq qp old))
    (fun old => rOff (retained_rates hp hr rp old))

def trySide (es : List Coupling) (ps side : List Key) : Option Layout :=
  (layouts es ps side).find? (matching es ps)

def firstLayout (es : List Coupling) (ps : List Key) (sides : List (List Key)) : Option Layout :=
  sides.findSome? (trySide es ps)

theorem first_layout_eq (es : List Coupling) (ps : List Key) (sides : List (List Key)) :
    firstLayout es ps sides = (sides.flatMap (layouts es ps)).find? (matching es ps) := by
  rw [List.find?_flatMap]
  rfl

def discover (es : List Coupling) (ps : List Key) : Option Layout :=
  let small := firstLayout es ps (smallSides ps)
  if small.isSome then small else firstLayout es ps (largeSides es ps)

private theorem first_layout_sound {es : List Coupling} {ps : List Key} {sides : List (List Key)}
    {l : Layout} (nd : ps.Nodup) (hit : firstLayout es ps sides = some l) : DegreeOne es ps l := by
  rw [first_layout_eq] at hit
  exact (matching_iff nd).mp (List.find?_some (p := matching es ps) hit)

theorem discover_sound {es : List Coupling} {ps : List Key} {l : Layout}
    (nd : ps.Nodup) (hit : discover es ps = some l) : DegreeOne es ps l := by
  dsimp only [discover] at hit
  split at hit <;> exact first_layout_sound nd hit

theorem discover_complete {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (h : DegreeOne es ps l) :
    ∃ out, discover es ps = some out := by
  obtain ⟨side,seen,rs,original⟩ := sides_complete sym nd h
  obtain ⟨l,trial,good⟩ := layouts_complete original
  cases early : firstLayout es ps (smallSides ps) with
  | some q => exact ⟨q,by simp [discover,early]⟩
  | none =>
    have good' := (matching_iff nd).mpr good
    rcases List.mem_append.mp seen with small | big
    · have present : l ∈ (smallSides ps).flatMap (layouts es ps) :=
        List.mem_flatMap.mpr ⟨side,small,trial⟩
      have rejected := List.find?_eq_none.mp ((first_layout_eq ..).symm.trans early) l present
      simp [good'] at rejected
    · have present : l ∈ (largeSides es ps).flatMap (layouts es ps) :=
        List.mem_flatMap.mpr ⟨side,big,trial⟩
      cases late : firstLayout es ps (largeSides es ps) with
      | none =>
        have rejected := List.find?_eq_none.mp ((first_layout_eq ..).symm.trans late) l present
        simp [good'] at rejected
      | some q => exact ⟨q,by simp [discover,early,late]⟩

#print axioms layouts_complete
#print axioms discover_sound
#print axioms discover_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
