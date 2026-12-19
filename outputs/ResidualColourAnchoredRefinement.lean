import ResidualColourTileKeys

/-! Shared neighbour-colour profiles with canonical numerical ranks. -/
namespace CanonicalResidual.ColourApexFold.AnchoredRefinement

open TileKeys (Renames lookup neighbourSum)

abbrev Ranks := List (Nat × Nat)

def startValue (ports : Edge) (x : Nat) : Nat :=
  if x = ports.1 then 1 else if x = ports.2 then 2 else 0

def start (g : Graph) (ports : Edge) : Ranks :=
  g.1.map fun x => (x,startValue ports x)

def base (g : Graph) : Nat := g.1.length + 3

def weight (g : Graph) (ranks : Ranks) (x : Nat) : Nat :=
  base g ^ min (g.1.length + 2) (lookup 0 ranks x)

def weights (g : Graph) (ranks : Ranks) : Ranks :=
  g.1.map fun x => (x,weight g ranks x)

def profile (g : Graph) (ranks table : Ranks) (x : Nat) : Nat :=
  lookup 0 ranks x + base g * neighbourSum g x (lookup 0 table)

def profiles (g : Graph) (ranks : Ranks) : Ranks :=
  let table := weights g ranks
  g.1.map fun x => (x,profile g ranks table x)

def lower (rows : Ranks) (value : Nat) : Nat :=
  (rows.filter fun r => r.2 < value).length

def compact (rows : Ranks) : Ranks :=
  rows.map fun r => (r.1,lower rows r.2)

def step (g : Graph) (ranks : Ranks) : Ranks := compact (profiles g ranks)

def refine (g : Graph) (ports : Edge) (rounds : Nat) : Ranks :=
  (step g)^[rounds] (start g ports)

def separates (rows : Ranks) : Bool :=
  let values := rows.map Prod.snd
  values.dedup.length == values.length

theorem separates_exact {rows : Ranks} : separates rows = true ↔ (rows.map Prod.snd).Nodup := by
  rw [separates,beq_iff_eq,List.nodup_iff_length_dedup_eq]

theorem lower_perm {xs ys : Ranks} (perm : (xs.map Prod.snd).Perm (ys.map Prod.snd)) (key : Nat) :
    lower xs key = lower ys key := by
  have matched := (perm.filter fun n => n < key).length_eq
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map] at matched
  exact matched

theorem lower_strict {rows : Ranks} {a b : Nat} (used : a ∈ rows.map Prod.snd) (lt : a < b) :
    lower rows a < lower rows b := by
  obtain ⟨tag,listed,eq⟩ := List.mem_map.mp used
  have nested : ((rows.filter fun r => r.2 < b).filter fun r => r.2 < a) =
      rows.filter fun r => r.2 < a := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
    exact ⟨And.left,fun h => ⟨h,h.trans lt⟩⟩
  unfold lower
  rw [← nested]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨tag,by simp [listed,eq,lt],by simp [eq]⟩

private theorem names_of_refine (g : Graph) (ports : Edge) (rounds : Nat) :
    ∃ key : Nat → Nat,refine g ports rounds = g.1.map fun x => (x,key x) := by
  cases rounds with
  | zero => exact ⟨startValue ports,rfl⟩
  | succ n =>
    rw [refine,Function.iterate_succ_apply']
    let ps := profiles g ((step g)^[n] (start g ports))
    exact ⟨fun x => lower ps (profile g ((step g)^[n] (start g ports))
      (weights g ((step g)^[n] (start g ports))) x),List.map_map⟩

theorem refine_eq_map (g : Graph) (ports : Edge) (rounds : Nat) :
    refine g ports rounds = g.1.map fun x => (x,lookup 0 (refine g ports rounds) x) := by
  obtain ⟨f,h⟩ := names_of_refine g ports rounds
  rw [h]
  exact List.map_congr_left (fun x hx => congrArg (Prod.mk x) (TileKeys.lookup_map 0 f hx).symm)

theorem read_start {g h : Graph} {u : Nat → Nat} (rename : Renames g h u) {p : Edge}
    (a : p.1 ∈ g.1) (b : p.2 ∈ g.1) {x : Nat} (listed : x ∈ g.1) :
    lookup 0 (start g p) x = lookup 0 (start h (u p.1,u p.2)) (u x) := by
  have used := rename.names.mem_iff.mp (List.mem_map_of_mem listed)
  have first : u x = u p.1 ↔ x = p.1 := ⟨rename.unique x listed p.1 a,congrArg u⟩
  have last : u x = u p.2 ↔ x = p.2 := ⟨rename.unique x listed p.2 b,congrArg u⟩
  simp only [start,TileKeys.lookup_map 0 _ listed,TileKeys.lookup_map 0 _ used,startValue,first,last]

private theorem lookup_step {g : Graph} (r : Ranks) {x : Nat} (used : x ∈ g.1) :
    lookup 0 (step g r) x = lower (profiles g r) (profile g r (weights g r) x) := by
  unfold step compact
  conv_lhs => unfold profiles; rw [List.map_map]
  exact TileKeys.lookup_map 0 (fun y => lower (profiles g r) (profile g r (weights g r) y)) used

theorem read_step {g h : Graph} {u : Nat → Nat} (rename : Renames g h u) {r s : Ranks}
    (previous : ∀ x ∈ g.1,lookup 0 r x = lookup 0 s (u x)) {x : Nat} (here : x ∈ g.1) :
    lookup 0 (step g r) x = lookup 0 (step h s) (u x) := by
  have size : g.1.length = h.1.length := by simpa only [List.length_map] using rename.names.length_eq
  have lifted {y : Nat} (hy : y ∈ g.1) : u y ∈ h.1 := rename.names.mem_iff.mp (List.mem_map_of_mem hy)
  have sameWeight (y : Nat) (hy : y ∈ g.1) :
      lookup 0 (weights g r) y = lookup 0 (weights h s) (u y) := by
    simp only [weights,TileKeys.lookup_map 0 _ hy,TileKeys.lookup_map 0 _ (lifted hy),
      weight,base,size,previous y hy]
  have sameProfile (y : Nat) (hy : y ∈ g.1) :
      profile g r (weights g r) y = profile h s (weights h s) (u y) := by
    rw [profile,profile,previous y hy,TileKeys.neighbour_sum_rename rename hy sameWeight]
    simp only [base,size]
  have multiset : ((profiles g r).map Prod.snd).Perm ((profiles h s).map Prod.snd) := by
    simp only [profiles,List.map_map,Function.comp_def]
    rw [List.map_congr_left sameProfile]
    simpa only [List.map_map,Function.comp_def] using (rename.names.map (profile h s (weights h s)))
  rw [lookup_step r here,lookup_step s (lifted here)]
  rw [sameProfile x here,lower_perm multiset]

theorem read_rename {g h : Graph} {u : Nat → Nat} (rename : Renames g h u) {p : Edge}
    (a : p.1 ∈ g.1) (b : p.2 ∈ g.1) (rounds : Nat) :
    ∀ x ∈ g.1,lookup 0 (refine g p rounds) x = lookup 0 (refine h (u p.1,u p.2) rounds) (u x) := by
  induction rounds with
  | zero => exact fun x hx => read_start rename a b hx
  | succ n ih =>
    intro x hx
    simp only [refine,Function.iterate_succ_apply']
    exact read_step rename ih hx

theorem automorphic_tie {g : Graph} {u : Nat → Nat} (symmetry : Renames g g u) {p : Edge}
    (a : p.1 ∈ g.1) (b : p.2 ∈ g.1) (first : u p.1 = p.1) (last : u p.2 = p.2)
    (rounds : Nat) {x : Nat} (present : x ∈ g.1) :
    lookup 0 (refine g p rounds) x = lookup 0 (refine g p rounds) (u x) := by
  have pins : (u p.1,u p.2) = p := Prod.ext first last
  simpa only [pins] using read_rename symmetry a b rounds x present

theorem read_below_base {g : Graph} {p : Edge} (n : Nat) {x : Nat} (present : x ∈ g.1) :
    lookup 0 (refine g p n) x < base g := by
  cases n with
  | zero =>
    change lookup 0 (start g p) x < base g
    rw [start,TileKeys.lookup_map 0 _ present]
    unfold startValue base
    split
    · omega
    · split <;> omega
  | succ n =>
    rw [refine,Function.iterate_succ_apply',lookup_step _ present]
    have bound := List.length_filter_le
      (fun z : Nat × Nat => z.2 < profile g ((step g)^[n] (start g p)) (weights g ((step g)^[n] (start g p))) x)
      (profiles g ((step g)^[n] (start g p)))
    unfold lower base
    simpa only [profiles,List.length_map] using bound.trans_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3))

theorem never_merges {g : Graph} {p : Edge} (n : Nat) {x y : Nat} (hx : x ∈ g.1) (hy : y ∈ g.1)
    (equalAtNext : lookup 0 (refine g p (n+1)) x = lookup 0 (refine g p (n+1)) y) :
    lookup 0 (refine g p n) x = lookup 0 (refine g p n) y := by
  let r := refine g p n
  let value := profile g r (weights g r)
  let codes := profiles g r
  have present {z : Nat} (used : z ∈ g.1) : value z ∈ codes.map Prod.snd :=
    List.mem_map.mpr ⟨(z,value z),List.mem_map_of_mem used,rfl⟩
  have equalRanks : lower codes (value x) = lower codes (value y) := by
    simpa only [codes,value,r,refine,Function.iterate_succ_apply',lookup_step _ hx,lookup_step _ hy] using equalAtNext
  have equalCodes : value x = value y := by
    rcases lt_trichotomy (value x) (value y) with smaller | same | larger
    · exact (Nat.ne_of_lt (lower_strict (present hx) smaller) equalRanks).elim
    · exact same
    · exact (Nat.ne_of_lt (lower_strict (present hy) larger) equalRanks.symm).elim
  have remains := congrArg (· % base g) equalCodes
  simpa only [value,profile,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (read_below_base n hx),
    Nat.mod_eq_of_lt (read_below_base n hy),r] using remains

end CanonicalResidual.ColourApexFold.AnchoredRefinement
