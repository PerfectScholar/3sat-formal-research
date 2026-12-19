import ResidualChoiceBundleSupport

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure

open Interface (Cell)

abbrev Offer := Group × Bundle
abbrev Link := Offer × Offer
abbrev Links := List Link
abbrev Board := Family × Links

def offers (a : Cell) : List Offer := a.2.map (a.1,·)

def pairTo (a : Offer) (b : Cell) : Links :=
  if a.1 == b.1 then []
  else ((offers b).filter (fun d => Support.compatible a.2 d.2)).map (a,·)

def initial (cells : Family) : Links :=
  cells.flatMap (fun a => (offers a).flatMap (fun b => cells.flatMap (pairTo b)))

def extendsThrough (ls : Links) (e : Link) (a : Cell) : Bool :=
  (a.1 == e.1.1) || (a.1 == e.2.1) ||
    (offers a).any (fun b => ls.contains (e.1,b) && ls.contains (e.2,b))

def prune (cells : Family) (ls : Links) : Links :=
  ls.filter (fun e => cells.all (extendsThrough ls e))

def step (board : Board) : Board := (board.1,prune board.1 board.2)

def Satisfies (cells : Family) (ls : Links) : Prop :=
  ∃ pick : Group → Bundle,
    (∀ a ∈ cells, pick a.1 ∈ a.2) ∧
      ∀ a ∈ cells, ∀ b ∈ cells, a.1 ≠ b.1 →
        ((a.1,pick a.1),(b.1,pick b.1)) ∈ ls

theorem offers_exact (a : Cell) (b : Offer) :
    b ∈ offers a ↔ b.1 = a.1 ∧ b.2 ∈ a.2 := by
  rcases b with ⟨g,d⟩
  simp only [offers,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,mem,rfl,rfl⟩
    exact ⟨rfl,mem⟩
  · rintro ⟨rfl,mem⟩
    exact ⟨d,mem,rfl,rfl⟩

theorem initial_exact (cells : Family) (a b : Offer) :
    (a,b) ∈ initial cells ↔
      (∃ x ∈ cells, a ∈ offers x) ∧ (∃ y ∈ cells, b ∈ offers y) ∧
        a.1 ≠ b.1 ∧ a.2.Disjoint b.2 := by
  have to_exact (a b : Offer) (y : Cell) :
      (a,b) ∈ pairTo a y ↔ b ∈ offers y ∧ a.1 ≠ b.1 ∧ a.2.Disjoint b.2 := by
    by_cases same : a.1 = y.1
    · simp only [pairTo,beq_iff_eq,same,ite_true,List.not_mem_nil,false_iff,not_and]
      intro seen
      rw [((offers_exact y b).mp seen).1]
      simp
    · simp only [pairTo,beq_iff_eq,same,ite_false,List.mem_map,List.mem_filter,Support.compatible_exact,
        Prod.mk.injEq,true_and]
      constructor
      · rintro ⟨d,⟨seen,apart⟩,sameB⟩
        subst d
        exact ⟨seen,fun eq => same (eq.trans ((offers_exact y b).mp seen).1),apart⟩
      · exact fun ⟨seen,_,apart⟩ => ⟨b,⟨seen,apart⟩,rfl⟩
  have sameLeft (d : Offer) (y : Cell) : (a,b) ∈ pairTo d y → d = a := by
    unfold pairTo
    split
    · simp
    · intro seen
      obtain ⟨_,_,eq⟩ := List.mem_map.mp seen
      exact congrArg Prod.fst eq
  constructor
  · intro seen
    simp only [initial,List.mem_flatMap] at seen
    obtain ⟨x,hx,d,hd,y,hy,listed⟩ := seen
    have key := sameLeft d y listed
    subst d
    obtain ⟨present,apart,consistent⟩ := (to_exact a b y).mp listed
    exact ⟨⟨x,hx,hd⟩,⟨y,hy,present⟩,apart,consistent⟩
  · rintro ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩,ne,apart⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr
      ⟨a,ha,List.mem_flatMap.mpr ⟨y,hy,(to_exact a b y).mpr ⟨hb,ne,apart⟩⟩⟩⟩

theorem initial_satisfies (cells : Family) : Satisfies cells (initial cells) ↔ Packable cells := by
  constructor
  · rintro ⟨pick,offered,links⟩
    refine ⟨pick,offered,fun a ha b hb ne => ?_⟩
    exact ((initial_exact cells _ _).mp (links a ha b hb ne)).2.2.2
  · rintro ⟨pick,offered,apart⟩
    refine ⟨pick,offered,fun a ha b hb ne => ?_⟩
    exact (initial_exact cells _ _).mpr ⟨⟨a,ha,(offers_exact _ _).mpr ⟨rfl,offered a ha⟩⟩,
      ⟨b,hb,(offers_exact _ _).mpr ⟨rfl,offered b hb⟩⟩,ne,apart a ha b hb ne⟩

theorem extends_exact (ls : Links) (e : Link) (a : Cell)
    (first : a.1 ≠ e.1.1) (second : a.1 ≠ e.2.1) :
    extendsThrough ls e a = true ↔
      ∃ b ∈ offers a, (e.1,b) ∈ ls ∧ (e.2,b) ∈ ls := by
  simp [extendsThrough,first,second,List.any_eq_true,Bool.and_eq_true]

theorem prune_sublist (cells : Family) (ls : Links) : List.Sublist (prune cells ls) ls :=
  List.filter_sublist

theorem prune_mono (cells : Family) {small large : Links} (sub : small ⊆ large) :
    prune cells small ⊆ prune cells large := by
  intro e live
  obtain ⟨present,through⟩ := List.mem_filter.mp live
  refine List.mem_filter.mpr ⟨sub present,List.all_eq_true.mpr (fun a ha => ?_)⟩
  by_cases first : a.1 = e.1.1
  · simp [extendsThrough,first]
  by_cases second : a.1 = e.2.1
  · simp [extendsThrough,second]
  obtain ⟨b,hb,left,right⟩ := (extends_exact small e a first second).mp (List.all_eq_true.mp through a ha)
  exact (extends_exact large e a first second).mpr ⟨b,hb,sub left,sub right⟩

theorem prune_satisfies (cells : Family) (ls : Links) :
    Satisfies cells (prune cells ls) ↔ Satisfies cells ls := by
  constructor
  · rintro ⟨pick,offered,links⟩
    exact ⟨pick,offered,fun a ha b hb ne => (prune_sublist cells ls).subset (links a ha b hb ne)⟩
  · rintro ⟨pick,offered,links⟩
    refine ⟨pick,offered,fun a ha b hb ne => List.mem_filter.mpr ⟨links a ha b hb ne,?_⟩⟩
    apply List.all_eq_true.mpr
    intro d hd
    by_cases sameA : d.1 = a.1
    · simp [extendsThrough,sameA]
    by_cases sameB : d.1 = b.1
    · simp [extendsThrough,sameB]
    exact (extends_exact ls _ d sameA sameB).mpr ⟨(d.1,pick d.1),
      (offers_exact _ _).mpr ⟨rfl,offered d hd⟩,
      links a ha d hd (Ne.symm sameA),links b hb d hd (Ne.symm sameB)⟩

def pairLive (ls : Links) (a b : Cell) : Bool :=
  (a.1 == b.1) || (offers a).any (fun s => (offers b).any (fun t => ls.contains (s,t)))

def passes (board : Board) : Bool :=
  board.1.all (fun a => !a.2.isEmpty && board.1.all (pairLive board.2 a))

theorem passes_of_satisfies {board : Board} (sat : Satisfies board.1 board.2) :
    passes board = true := by
  obtain ⟨pick,offered,links⟩ := sat
  apply List.all_eq_true.mpr
  intro a ha
  rw [Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr (fun b hb => ?_)⟩
  · simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun empty => List.not_mem_nil (List.isEmpty_iff.mp empty ▸ offered a ha))
  · by_cases same : a.1 = b.1
    · simp [pairLive,same]
    · rw [pairLive,Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨(a.1,pick a.1),(offers_exact _ _).mpr ⟨rfl,offered a ha⟩,
        List.any_eq_true.mpr ⟨(b.1,pick b.1),(offers_exact _ _).mpr ⟨rfl,offered b hb⟩,
          List.contains_iff_mem.mpr (links a ha b hb same)⟩⟩)

theorem passes_mono {cells : Family} {smaller larger : Links} (sub : smaller ⊆ larger)
    (yes : passes (cells,smaller) = true) : passes (cells,larger) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have check := List.all_eq_true.mp yes a ha
  rw [Bool.and_eq_true] at check ⊢
  refine ⟨check.1,List.all_eq_true.mpr (fun b hb => ?_)⟩
  have linked := List.all_eq_true.mp check.2 b hb
  rw [pairLive,Bool.or_eq_true] at linked ⊢
  rcases linked with equal | witness
  · exact Or.inl equal
  · obtain ⟨s,hs,some⟩ := List.any_eq_true.mp witness
    obtain ⟨t,ht,live⟩ := List.any_eq_true.mp some
    exact Or.inr (List.any_eq_true.mpr ⟨s,hs,List.any_eq_true.mpr
      ⟨t,ht,List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp live))⟩⟩)

theorem iterate_fst (board : Board) (n : Nat) : (step^[n] board).1 = board.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem iterate_sublist (board : Board) (n : Nat) : List.Sublist (step^[n] board).2 board.2 := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (prune_sublist _ _).trans ih

theorem iterate_satisfies (board : Board) (n : Nat) :
    Satisfies (step^[n] board).1 (step^[n] board).2 ↔ Satisfies board.1 board.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (prune_satisfies _ _).trans ih

def reduce (board : Board) : Board := step^[board.2.length] board

def close (cells : Family) : Board := reduce (cells,initial cells)

theorem reduce_fixed (board : Board) : step (reduce board) = reduce board := by
  have repeatFixed (n : Nat) (state : Board) (fuel : state.2.length ≤ n) :
      step (step^[n] state) = step^[n] state := by
    induction n generalizing state with
    | zero =>
      have sub := prune_sublist state.1 state.2
      exact Prod.ext rfl (sub.eq_of_length (Nat.le_antisymm sub.length_le (by omega)))
    | succ n ih =>
      by_cases fixed : step state = state
      · simpa [Function.iterate_fixed fixed] using fixed
      · have sub := prune_sublist state.1 state.2
        have lt : (step state).2.length < state.2.length := by
          apply Nat.lt_of_le_of_ne sub.length_le
          exact fun same => fixed (Prod.ext rfl (sub.eq_of_length same))
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact repeatFixed _ board le_rfl

theorem reduce_eq_fixed {board fixed : Board} {n : Nat}
    (reached : step^[n] board = fixed) (settled : step fixed = fixed)
    (room : n ≤ board.2.length) : reduce board = fixed := by
  obtain ⟨rest,size⟩ := Nat.exists_eq_add_of_le room
  rw [reduce,size,Nat.add_comm n rest,Function.iterate_add_apply,reached,Function.iterate_fixed settled]

theorem close_satisfies (cells : Family) : Satisfies (close cells).1 (close cells).2 ↔ Packable cells :=
  (iterate_satisfies (cells,initial cells) _).trans (initial_satisfies cells)

theorem fixed_subrelation_survives {cells : Family} {witness : Links}
    (listed : witness ⊆ initial cells) (fixed : prune cells witness = witness) :
    witness ⊆ (close cells).2 := by
  have retained (n : Nat) : witness ⊆ (step^[n] (cells,initial cells)).2 := by
    induction n with
    | zero => exact listed
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change witness ⊆ prune (step^[n] (cells,initial cells)).1 (step^[n] (cells,initial cells)).2
      rw [iterate_fst]
      exact fixed ▸ prune_mono cells ih
  exact retained _

theorem passes_of_fixed_subrelation {cells : Family} {witness : Links}
    (listed : witness ⊆ initial cells) (fixed : prune cells witness = witness)
    (yes : passes (cells,witness) = true) : passes (close cells) = true := by
  have result := passes_mono (fixed_subrelation_survives listed fixed) yes
  have same : (close cells).1 = cells := iterate_fst (cells,initial cells) _
  exact (show (cells,(close cells).2) = close cells from Prod.ext same.symm rfl) ▸ result

theorem close_supported {cells : Family} {e : Link} (live : e ∈ (close cells).2)
    {a : Cell} (present : a ∈ cells) (first : a.1 ≠ e.1.1) (second : a.1 ≠ e.2.1) :
    ∃ b ∈ offers a, (e.1,b) ∈ (close cells).2 ∧ (e.2,b) ∈ (close cells).2 := by
  have fixed : prune (close cells).1 (close cells).2 = (close cells).2 :=
    congrArg Prod.snd (reduce_fixed (cells,initial cells))
  have still : e ∈ prune (close cells).1 (close cells).2 := fixed.symm ▸ live
  have actual : a ∈ (close cells).1 := (iterate_fst (cells,initial cells) _).symm ▸ present
  exact (extends_exact _ e a first second).mp
    (List.all_eq_true.mp (List.mem_filter.mp still).2 a actual)

theorem reject_early {board : Board} {n : Nat} (within : n ≤ board.2.length)
    (no : passes (step^[n] board) = false) : passes (reduce board) = false := by
  obtain ⟨rest,size⟩ := Nat.exists_eq_add_of_le within
  rw [reduce,size,Nat.add_comm n rest,Function.iterate_add_apply]
  apply Bool.eq_false_iff.mpr
  intro yes
  let state := step^[n] board
  let after := step^[rest] state
  have same : after.1 = state.1 := iterate_fst state rest
  have still : passes (state.1,after.2) = true := by
    change passes after = true at yes
    exact (show (state.1,after.2) = after from Prod.ext same.symm rfl).symm ▸ yes
  have before : passes state = true := passes_mono (iterate_sublist state rest).subset still
  exact Bool.false_ne_true (no.symm.trans before)

theorem reject_sound {cells : Family} (no : passes (close cells) = false) : ¬ Packable cells :=
  fun yes => Bool.false_ne_true (no.symm.trans (passes_of_satisfies ((close_satisfies cells).mpr yes)))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure
