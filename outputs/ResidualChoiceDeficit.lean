import ResidualChoiceCapacityTransversal

/-! Measure the ordinary matching deficit by allowing a specified number of shared dummy colors. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit

open ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)

def code : Color → Choice
  | Sum.inl v => (1,v,false)
  | Sum.inr (i,j) => (i+1,j,true)

def ticket (i : Nat) : Choice := (0,i,false)

theorem code_injective : Function.Injective code := by
  rintro (a | ⟨i,j⟩) (b | ⟨u,v⟩) h <;> simp_all [code]

theorem ticket_injective : Function.Injective ticket := by intro a b h; exact congrArg (fun t : Choice => t.2.1) h

@[simp] theorem ticket_ne_code (i : Nat) (c : Color) : ticket i ≠ code c := by
  rcases c with v | ⟨j,k⟩ <;> simp [ticket,code]

@[simp] theorem code_ne_ticket (c : Color) (i : Nat) : code c ≠ ticket i := Ne.symm (ticket_ne_code i c)

def blocked (q : Input) (u v : Vertex) : Bool := q.1.2.contains (u,v) || q.1.2.contains (v,u)

theorem blocked_exact {q : Input} {u v : Vertex} : blocked q u v = true ↔ Adjacent q.1.2 u v := by
  simp [blocked,Adjacent]

def menu (q : Input) (row : List Vertex) : List OptionLabel :=
  q.2.filter (fun x => row.contains x.1 && !blocked q x.1 x.1)

theorem menu_exact {q : Input} (shape : Shape q) (i : At q) (x : OptionLabel) :
    x ∈ menu q q.1.1[i.val] ↔ (system q shape).offers i x := by
  obtain ⟨v,c⟩ := x
  simp only [menu,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',Bool.eq_false_iff,
    system,HasColor]
  have pass : (blocked q v v ≠ true) ↔ ¬ Adjacent q.1.2 v v := not_congr blocked_exact
  simp only [pass]
  tauto

def credits (k : Nat) : List Choice := (List.range k).map ticket

def padded (q : Input) (k : Nat) : Lists :=
  q.1.1.map (fun row => credits k ++ (menu q row).map (code ∘ Prod.snd))

private theorem padded_at {q : Input} (shape : Shape q) (k : Nat) (i : At q) (c : Choice) :
    c ∈ (padded q k)[i.val]'(by simp [padded]) ↔
      (∃ j < k, ticket j = c) ∨ (∃ x : OptionLabel, (system q shape).offers i x ∧ code x.2 = c) := by
  simp only [padded, List.getElem_map,List.mem_append,List.mem_map,credits,List.mem_range,
    Function.comp_apply,menu_exact shape]

theorem matching_le_rows {q : Input} (shape : Shape q) (m : Matching (system q shape)) :
    m.colors.card ≤ q.1.1.length := by
  simpa using Fintype.card_le_of_injective m.row m.distinct

theorem exists_maximum {q : Input} (shape : Shape q) :
    ∃ m : Matching (system q shape), ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card := by
  classical
  let p := system q shape
  let hasSize (n : Nat) := ∃ m : Matching p, m.colors.card = n
  let empty : Matching p := ⟨∅,fun c => False.elim (Finset.notMem_empty c.val c.property),
    fun c => False.elim (Finset.notMem_empty c.val c.property),fun a _ _ =>
    False.elim (Finset.notMem_empty a.val a.property),fun c => False.elim (Finset.notMem_empty c.val c.property),
    fun c => False.elim (Finset.notMem_empty c.val c.property)⟩
  have zero : hasSize 0 := ⟨empty,rfl⟩
  obtain ⟨m,size⟩ := Nat.findGreatest_spec (P := hasSize) (Nat.zero_le q.1.1.length) zero
  refine ⟨m,fun m' => ?_⟩
  rw [size]
  exact Nat.le_findGreatest (matching_le_rows shape m') ⟨m',rfl⟩

private theorem from_padded {q : Input} (shape : Shape q) {k : Nat} (has : Matchable (padded q k)) :
    ∃ m : Matching (system q shape), q.1.1.length - m.colors.card ≤ k := by
  classical
  let p := system q shape
  have lengths : (padded q k).length = q.1.1.length := by simp [padded]
  obtain ⟨pick,distinct,offered⟩ := has
  let sel (i : At q) := pick (Fin.cast lengths.symm i)
  have inj : Function.Injective sel := fun _ _ h => Fin.ext
    (congrArg (fun i : Fin (padded q k).length => i.val) (distinct h))
  have indexed : ∀ i : At q, (∃ j < k, ticket j = sel i) ∨
      (∃ x : OptionLabel, p.offers i x ∧ code x.2 = sel i) := fun i =>
    (padded_at shape k i (sel i)).mp (offered (Fin.cast lengths.symm i))
  let real : Finset (At q) := Finset.univ.filter (fun i => ∃ x : OptionLabel, p.offers i x ∧ code x.2 = sel i)
  let extra : Finset (At q) := Finset.univ \ real
  have realHit (i : {i // i ∈ real}) : ∃ x : OptionLabel, p.offers i.val x ∧ code x.2 = sel i.val :=
    (Finset.mem_filter.mp i.property).2
  let x (i : {i // i ∈ real}) := Classical.choose (realHit i)
  have info (i : {i // i ∈ real}) := Classical.choose_spec (realHit i)
  let codes := real.attach.image (fun i => (x i).2)
  have unique : Function.Injective (fun i : {i // i ∈ real} => (x i).2) := fun i j eq => Subtype.ext
    (inj ((info i).2.symm.trans ((congrArg code eq).trans (info j).2)))
  have representative (c : {c // c ∈ codes}) : ∃ i : {i // i ∈ real}, (x i).2 = c.val := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp c.property
    exact ⟨i,eq⟩
  let indexOf (c : {c // c ∈ codes}) := Classical.choose (representative c)
  have atTag (c : {c // c ∈ codes}) := Classical.choose_spec (representative c)
  let m : Matching p := ⟨codes,fun c => (indexOf c).val,fun c => x (indexOf c),fun a b eq =>
    Subtype.ext ((atTag a).symm.trans ((congrArg (fun i => (x i).2) (Subtype.ext eq)).trans (atTag b))),
    fun c => (info (indexOf c)).1,atTag⟩
  have card : m.colors.card = real.card := by
    change codes.card = real.card
    rw [Finset.card_image_of_injective _ unique,Finset.card_attach]
  have fits : extra.image sel ⊆ (credits k).toFinset := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have off := (Finset.mem_sdiff.mp hi).2
    rcases indexed i with ⟨j,jk,eq⟩ | ordinary
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr jk,eq⟩)
    · exact (off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ordinary⟩)).elim
  have extras := (Finset.card_le_card fits).trans (List.toFinset_card_le (credits k))
  rw [Finset.card_image_of_injective _ inj] at extras
  refine ⟨m,?_⟩
  rw [card,← show extra.card = q.1.1.length - real.card by
    simpa [extra] using Finset.card_sdiff_of_subset (Finset.subset_univ real)]
  simpa [credits] using extras

private theorem to_padded {q : Input} (shape : Shape q) {k : Nat} (m : Matching (system q shape))
    (enough : q.1.1.length - m.colors.card ≤ k) : Matchable (padded q k) := by
  classical
  let taken := m.colors.attach.image m.row
  let rest : Finset (At q) := Finset.univ \ taken
  have restCard : rest.card = q.1.1.length - m.colors.card := by
    have count : taken.card = m.colors.card := by simp [taken,Finset.card_image_of_injective _ m.distinct]
    rw [show rest = Finset.univ \ taken by rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),count]
    simp
  let order := Fintype.equivFin {i // i ∈ rest}
  have small : Fintype.card {i // i ∈ rest} ≤ k := by simpa [Fintype.card_coe,restCard] using enough
  have takenAt {i : At q} (h : i ∈ taken) : ∃ c : {c // c ∈ m.colors}, m.row c = i := by
    obtain ⟨c,_,eq⟩ := Finset.mem_image.mp h
    exact ⟨c,eq⟩
  have remainingAt {i : At q} (h : i ∉ taken) : i ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
  let sel (i : At q) : Choice := if h : i ∈ taken then code (Classical.choose (takenAt h)).val
    else ticket (order ⟨i,remainingAt h⟩).val
  have inj : Function.Injective sel := by
    intro i j eq
    by_cases hi : i ∈ taken <;> by_cases hj : j ∈ taken
    · simp only [sel,dite_eq_left hi,dite_eq_left hj] at eq
      have same := Subtype.ext (code_injective eq)
      exact (Classical.choose_spec (takenAt hi)).symm.trans (same ▸ Classical.choose_spec (takenAt hj))
    · simp [sel,hi,hj] at eq
    · simp [sel,hi,hj] at eq
    · simp only [sel,dite_eq_right hi,dite_eq_right hj] at eq
      exact congrArg Subtype.val (order.injective (Fin.ext (ticket_injective eq)))
  have lists : (padded q k).length = q.1.1.length := by simp [padded]
  refine ⟨fun i => sel (Fin.cast lists i),fun _ _ h => Fin.ext (congrArg (fun i : At q => i.val) (inj h)),fun i => ?_⟩
  let index := Fin.cast lists i
  apply (padded_at shape k index (sel index)).mpr
  by_cases h : index ∈ taken
  · let c := Classical.choose (takenAt h)
    have atRow : m.row c = index := Classical.choose_spec (takenAt h)
    refine Or.inr ⟨m.option c,atRow ▸ m.offered c,?_⟩
    simp only [sel,dite_eq_left h]
    exact congrArg code (m.correct c)
  · exact Or.inl ⟨_,(order ⟨index,remainingAt h⟩).isLt.trans_le small,by simp [sel,h]⟩

def within (q : Input) (k : Nat) : Bool := decideMatch (padded q k)

theorem within_exact {q : Input} (shape : Shape q) (maximal : Matching (system q shape))
    (largest : ∀ m : Matching (system q shape), m.colors.card ≤ maximal.colors.card) (k : Nat) :
    within q k = true ↔ q.1.1.length - maximal.colors.card ≤ k := by
  rw [within,decideMatch_exact]
  exact ⟨fun h => by
    obtain ⟨m,count⟩ := from_padded shape h
    exact (Nat.sub_le_sub_left (largest m) _).trans count,
    to_padded shape maximal⟩

def measure (q : Input) (cap : Nat) : Option Nat := (List.range (cap+1)).find? (within q)

theorem measure_exact {q : Input} (shape : Shape q) (maximal : Matching (system q shape))
    (largest : ∀ m : Matching (system q shape), m.colors.card ≤ maximal.colors.card) (cap : Nat) :
    measure q cap = if q.1.1.length - maximal.colors.card ≤ cap then
      some (q.1.1.length - maximal.colors.card) else none := by
  let deficit := q.1.1.length - maximal.colors.card
  have result (k : Nat) : within q k = true ↔ deficit ≤ k := within_exact shape maximal largest k
  unfold measure
  by_cases le : deficit ≤ cap
  · rw [ite_eq_left le,List.find?_eq_some_iff_getElem]
    refine ⟨(result _).mpr le_rfl,deficit,by simp; omega,?_,?_⟩
    · simp [deficit]
    · intro j earlier
      simp only [List.getElem_range]
      have no : within q j ≠ true := fun yes => Nat.not_le_of_lt earlier ((result j).mp yes)
      cases h : within q j
      · rfl
      · exact (no h).elim
  · rw [ite_eq_right le,List.find?_eq_none]
    intro k used yes
    have bound := List.mem_range.mp used
    have fits := (result k).mp yes
    omega

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit
