import ResidualColourSignedPairHardness

/-! Every odd wheel is an edge-minimal obstruction to three colours. -/
namespace CanonicalResidual.ColourApexFold.SignedPairs.PaletteWheel

def rimSize (n : Nat) : Nat := 2*n+3

def next (r x : Nat) : Nat := if x+1 = r then 0 else x+1

def spoke (r i : Nat) : Edge := (r,i)

def rim (r i : Nat) : Edge := (i,next r i)

def wheel (n : Nat) : Graph :=
  let r := rimSize n
  (r :: List.range r,(List.range r).map (spoke r) ++ (List.range r).map (rim r))

theorem wheel_length (n : Nat) : (wheel n).2.length = 2*rimSize n := by
  simp only [wheel,List.length_append,List.length_map,List.length_range]
  omega

theorem wheel_edges_nodup (n : Nat) : (wheel n).2.Nodup := by
  let r := rimSize n
  change ((List.range r).map (spoke r) ++ (List.range r).map (rim r)).Nodup
  rw [List.nodup_append]
  refine ⟨List.nodup_range.map (fun x y same => congrArg Prod.snd same),
    List.nodup_range.map (fun x y same => congrArg Prod.fst same),?_⟩
  intro e a f b same
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨y,small,rfl⟩ := List.mem_map.mp b
  have eq : r = y := congrArg Prod.fst same
  exact (Nat.ne_of_lt (List.mem_range.mp small)) eq.symm

private theorem live_hub (n : Nat) : rimSize n ∈ (wheel n).1 := List.mem_cons_self

private theorem live_rim {n i : Nat} (small : i < rimSize n) : i ∈ (wheel n).1 :=
  List.mem_cons_of_mem _ (List.mem_range.mpr small)

private theorem used_spoke {n i : Nat} (small : i < rimSize n) : spoke (rimSize n) i ∈ (wheel n).2 :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr small))

private theorem used_rim {n i : Nat} (small : i < rimSize n) : rim (rimSize n) i ∈ (wheel n).2 :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr small))

private theorem next_small {r x : Nat} (small : x < r) : next r x < r := by
  unfold next
  split <;> omega

private theorem next_injective {r x y : Nat} (_smallX : x < r) (_smallY : y < r)
    (same : next r x = next r y) : x = y := by
  unfold next at same
  split at same <;> split at same <;> omega

private theorem next_ne_self {r x : Nat} (wide : 1 < r) (_small : x < r) : next r x ≠ x := by
  unfold next
  split <;> omega

private def distance (r start x : Nat) : Nat := if start ≤ x then x-start else r-start+x

private theorem next_distance {r start x : Nat} (a : start < r) (_b : x < r)
    (noWrap : next r x ≠ start) : distance r start (next r x) = distance r start x + 1 := by
  unfold next at noWrap ⊢
  unfold distance
  split at noWrap <;> split <;> split <;> split <;> omega

private def alternating (x : Nat) : Fin 3 :=
  ⟨x%2, (Nat.mod_lt _ (by decide : 0 < 2)).trans (by decide)⟩

private theorem alternating_apart (x : Nat) : alternating x ≠ alternating (x+1) := by
  intro same
  have eq : x%2 = (x+1)%2 := congrArg Fin.val same
  omega

private theorem alternating_not_hub (x : Nat) : alternating x ≠ 2 := by
  intro same
  have eq : x%2 = 2 := congrArg Fin.val same
  omega

private theorem binary_alternates (a b seed hub : Fin 3) :
    a ≠ hub → b ≠ hub → seed ≠ hub → a ≠ b → (b == seed) = !(a == seed) := by
  fin_cases a <;> fin_cases b <;> fin_cases seed <;> fin_cases hub <;> decide

theorem not_colourable (n : Nat) : ¬ Colourable (wheel n) 3 := by
  rintro ⟨m,proper⟩
  let r := rimSize n
  have positive : 0 < r := by unfold r rimSize; omega
  have offHub {i : Nat} (small : i < r) : m i ≠ m r :=
    (proper r (live_hub n) i (live_rim small) (adjacent_iff.mpr (.inl (used_spoke small)))).symm
  have near {i : Nat} (small : i < r) : m i ≠ m (next r i) :=
    proper i (live_rim small) (next r i) (live_rim (next_small small)) (adjacent_iff.mpr (.inl (used_rim small)))
  have alternates : ∀ i < r,(m i == m 0) = (i%2 == 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have before : i < r := by omega
      have openEnd : next r i = i+1 := by unfold next; exact ite_eq_right (by omega)
      have different : m i ≠ m (i+1) := by simpa only [openEnd] using near before
      have flip := binary_alternates (m i) (m (i+1)) (m 0) (m r)
        (offHub before) (offHub hi) (offHub positive) different
      change (m (i+1) == m 0) = ((i+1)%2 == 0)
      rw [flip,ih before]
      have part : i%2 = 0 ∨ i%2 = 1 := by omega
      rcases part with h | h
      · have nextBit : (i+1)%2 = 1 := by omega
        rw [h,nextBit]; decide
      · have nextBit : (i+1)%2 = 0 := by omega
        rw [h,nextBit]; decide
  have lastIn : r-1 < r := by omega
  have lastEven : (r-1)%2 = 0 := by unfold r rimSize; omega
  have same : m (r-1) = m 0 := beq_iff_eq.mp (by simpa only [lastEven,beq_self_eq_true] using alternates _ lastIn)
  have closing : next r (r-1) = 0 := by unfold next; exact ite_eq_left (by omega)
  exact near lastIn (closing ▸ same)

private theorem omit_spoke {n i : Nat} (iIn : i < rimSize n) :
    ∃ m : Palette,∀ e ∈ (wheel n).2,e ≠ spoke (rimSize n) i → m e.1 ≠ m e.2 := by
  let r := rimSize n
  let m (x : Nat) := if x = r ∨ x = i then (2 : Fin 3) else alternating (distance r i x)
  refine ⟨m,?_⟩
  intro e source other
  rcases List.mem_append.mp source with isSpoke | isRim
  · obtain ⟨x,listed,rfl⟩ := List.mem_map.mp isSpoke
    have small : x < r := List.mem_range.mp listed
    have notI : x ≠ i := fun same => other (congrArg (spoke r) same)
    have notHub : x ≠ r := Nat.ne_of_lt small
    change m r ≠ m x
    simpa only [m,or_true,or_false,notI,notHub,true_or,or_false,ite_true,ite_false] using
      (alternating_not_hub (distance r i x)).symm
  · obtain ⟨x,listed,rfl⟩ := List.mem_map.mp isRim
    have small : x < r := List.mem_range.mp listed
    let y := next r x
    have ySmall : y < r := next_small small
    have xOff : x ≠ r := Nat.ne_of_lt small
    have yOff : y ≠ r := Nat.ne_of_lt ySmall
    have apart : y ≠ x := next_ne_self (by unfold r rimSize; omega) small
    change m x ≠ m y
    by_cases xIs : x = i
    · have yIs : y ≠ i := fun eq => apart (eq.trans xIs.symm)
      simpa only [m,xOff,yOff,xIs,yIs,false_or,or_true,ite_true,ite_false] using
        (alternating_not_hub (distance r i y)).symm
    · by_cases yIs : y = i
      · simpa only [m,xOff,yOff,xIs,yIs,false_or,or_true,ite_true,ite_false] using alternating_not_hub (distance r i x)
      · have step : distance r i y = distance r i x + 1 := next_distance iIn small yIs
        simpa only [m,xOff,yOff,xIs,yIs,false_or,ite_false,step] using alternating_apart (distance r i x)

private theorem omit_rim {n i : Nat} (iIn : i < rimSize n) :
    ∃ m : Palette,∀ e ∈ (wheel n).2,e ≠ rim (rimSize n) i → m e.1 ≠ m e.2 := by
  let r := rimSize n
  let start := next r i
  let m (x : Nat) := if x = r then (2 : Fin 3) else alternating (distance r start x)
  refine ⟨m,?_⟩
  intro e source other
  rcases List.mem_append.mp source with isSpoke | isRim
  · obtain ⟨x,listed,rfl⟩ := List.mem_map.mp isSpoke
    have small : x < r := List.mem_range.mp listed
    change m r ≠ m x
    simpa only [m,ite_true,Nat.ne_of_lt small,ite_false] using (alternating_not_hub (distance r start x)).symm
  · obtain ⟨x,listed,rfl⟩ := List.mem_map.mp isRim
    have small : x < r := List.mem_range.mp listed
    have ySmall := next_small small
    have differs : next r x ≠ start := fun eq =>
      other (congrArg (rim r) (next_injective small iIn eq))
    have step : distance r start (next r x) = distance r start x + 1 :=
      next_distance (next_small iIn) small differs
    change m x ≠ m (next r x)
    simpa only [m,Nat.ne_of_lt small,Nat.ne_of_lt ySmall,ite_false,step] using alternating_apart (distance r start x)

theorem colour_without_edge {n : Nat} {missing : Edge} (on : missing ∈ (wheel n).2) :
    ∃ m : Palette,∀ e ∈ (wheel n).2,e ≠ missing → m e.1 ≠ m e.2 := by
  rcases List.mem_append.mp on with isSpoke | isRim
  · obtain ⟨i,listed,rfl⟩ := List.mem_map.mp isSpoke
    exact omit_spoke (List.mem_range.mp listed)
  · obtain ⟨i,listed,rfl⟩ := List.mem_map.mp isRim
    exact omit_rim (List.mem_range.mp listed)

theorem loopless (n : Nat) : ∀ e ∈ (wheel n).2,e.1 ≠ e.2 := by
  intro e used
  rcases List.mem_append.mp used with isSpoke | isRim
  · obtain ⟨v,listed,rfl⟩ := List.mem_map.mp isSpoke
    exact (Nat.ne_of_lt (List.mem_range.mp listed : v < rimSize n)).symm
  · obtain ⟨v,listed,rfl⟩ := List.mem_map.mp isRim
    have different := next_ne_self (r := rimSize n) (by unfold rimSize; omega) (List.mem_range.mp listed)
    exact different.symm

end CanonicalResidual.ColourApexFold.SignedPairs.PaletteWheel
