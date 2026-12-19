import ResidualChoiceBundlePairClosure

/-! Mutually exclusive offers can consume an ordinal class even when their original
colors are disjoint. For equal-size menus this projection gives a pigeonhole test. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Ordinal

open Interface (Cell)

abbrev Numbered := Offer × Nat
abbrev Rule := Link × Cell

def widthCells (cells : Family) (k : Nat) : Family :=
  cells.filter (fun a => a.2.length == k)

def numberCell (a : Cell) : List Numbered :=
  a.2.zipIdx.map (fun p => ((a.1,p.1),p.2))

def numbered (cells : Family) : List Numbered := cells.flatMap numberCell

def checkPair (ls : Links) (expected : Bool) (a b : Numbered) : Bool :=
  (a.2 != b.2) || (a.1.1 == b.1.1) || (ls.contains (a.1,b.1) == expected)

def restrict (cells : Family) (k : Nat) (ls : Links) (expected : Bool) : Bool :=
  let active := widthCells cells k
  let entries := numbered active
  decide (k < (active.map Prod.fst).dedup.length) &&
    entries.all (fun a => entries.all (checkPair ls expected a))

def reject (k : Nat) (board : Board) : Bool := restrict board.1 k board.2 false

def rejectAny (board : Board) : Bool :=
  (board.1.map (fun a => a.2.length)).any (fun k => reject k board)

theorem restrict_sound {cells : Family} {k : Nat} {known allowed : Links} {expected : Bool}
    (absent : ∀ e : Link, known.contains e = expected → e ∉ allowed)
    (overfull : restrict cells k known expected = true) : ¬ Satisfies cells allowed := by
  classical
  let active := widthCells cells k
  let keys := (active.map Prod.fst).dedup
  let Pool := {g // g ∈ keys.toFinset}
  have tests : k < keys.length ∧
      ∀ a ∈ numbered active, ∀ b ∈ numbered active, checkPair known expected a b = true := by
    simpa only [restrict,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using overfull
  rintro ⟨pick,offered,links⟩
  have find (g : Pool) : ∃ a ∈ active, a.1 = g.val := by
    exact List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp g.property))
  let cell (g : Pool) : Cell := Classical.choose (find g)
  have recognized (g : Pool) : cell g ∈ active ∧ (cell g).1 = g.val := Classical.choose_spec (find g)
  have inCells (g : Pool) : cell g ∈ cells := (List.mem_filter.mp (recognized g).1).1
  have length (g : Pool) : (cell g).2.length = k :=
    beq_iff_eq.mp (List.mem_filter.mp (recognized g).1).2
  have indexed (g : Pool) : ∃ n : Fin k, ((cell g).2)[n.val]? = some (pick g.val) := by
    obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp
      ((recognized g).2 ▸ offered (cell g) (inCells g))
    have below := (List.getElem?_eq_some_iff.mp seen).1
    exact ⟨⟨i,length g ▸ below⟩,seen⟩
  let representative (g : Pool) : Fin k := Classical.choose (indexed g)
  have listed (g : Pool) : ((g.val,pick g.val),(representative g).val) ∈ numbered active := by
    have pos : (pick g.val,(representative g).val) ∈ (cell g).2.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (Classical.choose_spec (indexed g))
    have numberedHere : (((cell g).1,pick g.val),(representative g).val) ∈ numberCell (cell g) :=
      List.mem_map_of_mem pos
    exact List.mem_flatMap.mpr ⟨cell g,(recognized g).1,(recognized g).2 ▸ numberedHere⟩
  have injective : Function.Injective representative := by
    intro a b same
    by_contra different
    have ne : a.val ≠ b.val := fun eq => different (Subtype.ext eq)
    have equalPos := congrArg Fin.val same
    have guard := tests.2 _ (listed a) _ (listed b)
    have hit : known.contains ((a.val,pick a.val),(b.val,pick b.val)) = expected := by
      have off : (a.val == b.val) = false := Bool.eq_false_iff.mpr (fun eq => ne (beq_iff_eq.mp eq))
      simpa [checkPair,equalPos,off] using guard
    have groups : (cell a).1 ≠ (cell b).1 := by simpa only [(recognized a).2,(recognized b).2] using ne
    have yes := links (cell a) (inCells a) (cell b) (inCells b) groups
    exact absent _ hit (by simpa only [(recognized a).2,(recognized b).2] using yes)
  have card := Fintype.card_le_of_injective representative injective
  have size : keys.toFinset.card = keys.length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  change Fintype.card {g : Group // g ∈ keys.toFinset} ≤ Fintype.card (Fin k) at card
  rw [Fintype.card_coe,Fintype.card_fin,size] at card
  exact (Nat.not_lt_of_ge card) tests.1

theorem reject_sound {k : Nat} {board : Board} (yes : reject k board = true) :
    ¬ Satisfies board.1 board.2 :=
  restrict_sound (fun _ no present => Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr present))) yes

theorem rejectAny_sound {board : Board} (yes : rejectAny board = true) : ¬ Satisfies board.1 board.2 := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp yes
  exact reject_sound hit

def directlyUnavailable (known : Links) (e : Link) : Bool :=
  (e.1.1 == e.2.1) || !(Support.compatible e.1.2 e.2.2) || known.contains e

def validRule (cells : Family) (known : Links) (r : Rule) : Bool :=
  cells.contains r.2 &&
    (r.2.1 != r.1.1.1) && (r.2.1 != r.1.2.1) &&
    (offers r.2).all (fun b => directlyUnavailable known (r.1.1,b) || directlyUnavailable known (r.1.2,b))

def checkTrace (cells : Family) (rules : List Rule) : Bool :=
  rules.zipIdx.all (fun p => validRule cells ((rules.take p.2).map Prod.fst) p.1)

private theorem unavailable_sound {cells : Family} {known : Links}
    (sound : ∀ e ∈ known, e ∉ (close cells).2) {e : Link}
    (check : directlyUnavailable known e = true) : e ∉ (close cells).2 := by
  intro live
  have old : e ∈ initial cells := (iterate_sublist (cells,initial cells) _).subset live
  obtain ⟨first,second,distinct,apart⟩ := (initial_exact cells e.1 e.2).mp (by cases e; exact old)
  have cases : (e.1.1 = e.2.1 ∨ Support.compatible e.1.2 e.2.2 = false) ∨ e ∈ known := by
    simpa only [directlyUnavailable,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
      Bool.not_eq_true'] using check
  rcases cases with (same | incompatible) | excluded
  · exact distinct same
  · have yes := (Support.compatible_exact _ _).mpr apart
    rw [yes] at incompatible
    contradiction
  · exact sound _ excluded live

private theorem validRule_sound {cells : Family} {known : Links}
    (sound : ∀ e ∈ known, e ∉ (close cells).2) {r : Rule}
    (check : validRule cells known r = true) : r.1 ∉ (close cells).2 := by
  have valid : ((r.2 ∈ cells ∧ r.2.1 ≠ r.1.1.1) ∧ r.2.1 ≠ r.1.2.1) ∧
      ∀ b ∈ offers r.2, directlyUnavailable known (r.1.1,b) = true ∨
        directlyUnavailable known (r.1.2,b) = true := by
    simpa only [validRule,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,bne_iff_ne,
      Bool.or_eq_true] using check
  intro live
  obtain ⟨b,whereAt,first,second⟩ := close_supported live valid.1.1.1 valid.1.1.2 valid.1.2
  exact (valid.2 b whereAt).elim (fun no => unavailable_sound sound no first)
    (fun no => unavailable_sound sound no second)

theorem trace_sound {cells : Family} {rules : List Rule} (yes : checkTrace cells rules = true) :
    ∀ e ∈ rules.map Prod.fst, e ∉ (close cells).2 := by
  have perIndex (i : Nat) : ∀ r : Rule, rules[i]? = some r → r.1 ∉ (close cells).2 := by
    induction i using Nat.strong_induction_on with
    | ind i smaller =>
      intro r atI
      have listed : (r,i) ∈ rules.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
      have check := List.all_eq_true.mp yes (r,i) listed
      apply validRule_sound (known := (rules.take i).map Prod.fst) _ check
      intro e earlier
      obtain ⟨p,seen,rfl⟩ := List.mem_map.mp earlier
      obtain ⟨j,index⟩ := List.mem_iff_getElem?.mp seen
      have before := ((List.getElem?_eq_some_iff.mp index).1).trans_le (List.length_take_le i rules)
      rw [List.getElem?_take_of_lt before] at index
      exact smaller j before p index
  intro e listed
  obtain ⟨r,present,rfl⟩ := List.mem_map.mp listed
  obtain ⟨i,same⟩ := List.mem_iff_getElem?.mp present
  exact perIndex i r same

theorem traced_reject {cells : Family} {rules : List Rule} {k : Nat}
    (trace : checkTrace cells rules = true)
    (chosen : restrict cells k (rules.map Prod.fst) true = true) : reject k (close cells) = true := by
  have same : (close cells).1 = cells := iterate_fst (cells,initial cells) _
  have yes := (Bool.and_eq_true _ _).mp chosen
  unfold reject restrict
  rw [same]
  refine (Bool.and_eq_true _ _).mpr ⟨yes.1,List.all_eq_true.mpr (fun a ha => ?_)⟩
  apply List.all_eq_true.mpr
  intro b hb
  have ok := List.all_eq_true.mp (List.all_eq_true.mp yes.2 a ha) b hb
  by_cases index : a.2 = b.2
  · by_cases group : a.1.1 = b.1.1
    · simp [checkPair,group]
    have needed : (a.1,b.1) ∈ rules.map Prod.fst := by
      simpa [checkPair,index,group] using ok
    have no := trace_sound trace _ needed
    simp [checkPair,no]
  · simp [checkPair,index]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Ordinal
