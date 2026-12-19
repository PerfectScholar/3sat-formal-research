import ResidualPhaseBinaryAffineNative

namespace CanonicalResidual.ProjectionWidth.ChoicePath

open Cslib.Logic.PL
open BinaryAffine (Lit blocked)

abbrev Query := CNF Nat × Clause Nat
abbrev State := Bool × Clause Nat

def compatible (table : CNF Nat) (a b : Lit) : Bool := !blocked table [a,b]
def live (q : Query) (a : Lit) : Bool := !blocked q.1 (a :: q.2)
def across (table : CNF Nat) (p r : Clause Nat) : Bool :=
  p.all fun a => r.all (compatible table a)

def ordered (table : CNF Nat) (rows : CNF Nat) : Bool :=
  rows.zipIdx.all fun p => rows.zipIdx.all fun r =>
    decide (r.2 ≤ p.2+1) || across table p.1 r.1

def advance (q : Query) (s : State) (r : Clause Nat) : State :=
  (false,r.filter fun a => live q a && (s.1 || s.2.any (compatible q.1 a)))

def scan (q : Query) (rows : CNF Nat) : State :=
  rows.foldr (fun r s => advance q s r) (true,[])

def possible (q : Query) (rows : CNF Nat) : Bool :=
  let s := scan q rows
  !blocked q.1 q.2 && (s.1 || !s.2.isEmpty)

inductive Selection (q : Query) : CNF Nat → List Lit → Prop
  | nil : Selection q [] []
  | cons {r : Clause Nat} {rs : CNF Nat} {a : Lit} {as : List Lit} :
      a ∈ r → live q a = true →
      (∀ b, as.head? = some b → compatible q.1 a b = true) →
      Selection q rs as → Selection q (r :: rs) (a :: as)

theorem viable_iff (q : Query) (rows : CNF Nat) (a : Lit) :
    a ∈ (scan q rows).2 ↔ ∃ tail, Selection q rows (a :: tail) := by
  induction rows generalizing a with
  | nil =>
    simp only [scan,List.foldr_nil,List.not_mem_nil,false_iff]
    rintro ⟨_, h⟩
    cases h
  | cons r rs ih =>
    change a ∈ r.filter (fun x => live q x && ((scan q rs).1 || (scan q rs).2.any (compatible q.1 x))) ↔ _
    simp only [List.mem_filter,Bool.and_eq_true,Bool.or_eq_true]
    constructor
    · rintro ⟨member,ready,link⟩
      cases rs with
      | nil => exact ⟨[],.cons member ready (by simp) .nil⟩
      | cons s ss =>
        have flag : (scan q (s::ss)).1 = false := rfl
        obtain ⟨b,viable,edge⟩ := List.any_eq_true.mp (link.resolve_left (by simp [flag]))
        obtain ⟨bs,later⟩ := (ih b).mp viable
        exact ⟨b::bs,.cons member ready (by intro k hk; cases Option.some.inj hk; exact edge) later⟩
    · rintro ⟨as,h⟩
      cases h with
      | cons used ready connected later =>
        refine ⟨used,ready,?_⟩
        cases later with
        | nil => exact Or.inl rfl
        | @cons p ps b bs usedB readyB linkB tail =>
          exact Or.inr (List.any_eq_true.mpr ⟨b,(ih b).mpr ⟨bs,.cons usedB readyB linkB tail⟩,connected b rfl⟩)

theorem possible_iff (q : Query) (rows : CNF Nat) : possible q rows = true ↔
    blocked q.1 q.2 = false ∧ ∃ picks, Selection q rows picks := by
  cases rows with
  | nil => simp [possible,scan]; exact fun _ => ⟨[],.nil⟩
  | cons r rs =>
    have flag : (scan q (r::rs)).1 = false := rfl
    simp only [possible,flag,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true']
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro notEmpty
      cases eq : (scan q (r::rs)).2 with
      | nil => simp [eq] at notEmpty
      | cons a tail =>
        have member : a ∈ (scan q (r::rs)).2 := by rw [eq]; exact List.mem_cons_self
        obtain ⟨chosen,path⟩ := (viable_iff q (r::rs) a).mp member
        exact ⟨_,path⟩
    · rintro ⟨picks,path⟩
      cases path with
      | @cons _ _ a as chosen ready adjacent tail =>
        have member := (viable_iff q (r::rs) a).mpr ⟨as,.cons chosen ready adjacent tail⟩
        cases eq : (scan q (r::rs)).2 <;> simp_all

theorem ordered_iff (table : CNF Nat) (rows : CNF Nat) : ordered table rows = true ↔
    ∀ p i r j, (p,i) ∈ rows.zipIdx → (r,j) ∈ rows.zipIdx → i+1 < j → across table p r = true := by
  constructor
  · intro h p i r j hp hr gap
    have ok := List.all_eq_true.mp (List.all_eq_true.mp h (p,i) hp) (r,j) hr
    simpa [Nat.not_le_of_gt gap] using ok
  · intro h
    apply List.all_eq_true.mpr
    rintro ⟨p,i⟩ hp
    apply List.all_eq_true.mpr
    rintro ⟨r,j⟩ hr
    by_cases close : j ≤ i+1
    · simp [close]
    · simp [close,h p i r j hp hr (Nat.lt_of_not_ge close)]

private theorem zip_tail (head : A) {tail : List A} {item : A} {i : Nat}
    (h : (item,i) ∈ tail.zipIdx) : (item,i+1) ∈ (head::tail).zipIdx := by
  apply List.mem_zipIdx_iff_getElem?.mpr
  simpa using List.mem_zipIdx_iff_getElem?.mp h

theorem ordered_tail {table : CNF Nat} {r : Clause Nat} {rs : CNF Nat}
    (ok : ordered table (r::rs) = true) : ordered table rs = true := by
  apply (ordered_iff ..).mpr
  intro p i s j hp hs gap
  exact (ordered_iff ..).mp ok p (i+1) s (j+1) (zip_tail r hp) (zip_tail r hs) (by omega)

theorem ordered_far {table : CNF Nat} {p r s : Clause Nat} {rs : CNF Nat}
    (ok : ordered table (p::r::rs) = true) (used : s ∈ rs) : across table p s = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
  have located : (rs[i],i) ∈ rs.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  exact (ordered_iff ..).mp ok p 0 _ ((i+1)+1) List.mem_cons_self
    (zip_tail p (zip_tail r located)) (by omega)

theorem selected_in_rows {q : Query} {rows : CNF Nat} {picks : List Lit}
    (path : Selection q rows picks) : ∀ a ∈ picks, ∃ r ∈ rows, a ∈ r := by
  induction path with
  | nil => simp
  | @cons r rs a as member _ _ _ ih =>
    intro b used
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨r,List.mem_cons_self,member⟩
    · obtain ⟨p,hp,hb⟩ := ih b later
      exact ⟨p,List.mem_cons_of_mem _ hp,hb⟩

theorem selected_live {q : Query} {rows : CNF Nat} {picks : List Lit}
    (path : Selection q rows picks) : ∀ a ∈ picks, live q a = true := by
  induction path with
  | nil => simp
  | cons _ ready _ _ ih =>
    intro b used
    rcases List.mem_cons.mp used with rfl | later
    · exact ready
    · exact ih b later

theorem selected_pairs {q : Query} {rows : CNF Nat} {picks : List Lit}
    (path : Selection q rows picks) (ok : ordered q.1 rows = true) :
    picks.Pairwise (fun a b => compatible q.1 a b = true) := by
  induction path with
  | nil => exact List.Pairwise.nil
  | @cons r rs a as member _ adjacent later ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (ordered_tail ok)⟩
    intro b inside
    cases later with
    | nil => simp at inside
    | @cons p ps c cs _ _ _ tail =>
      rcases List.mem_cons.mp inside with rfl | far
      · exact adjacent _ rfl
      · obtain ⟨s,hs,hb⟩ := selected_in_rows tail b far
        exact List.all_eq_true.mp (List.all_eq_true.mp (ordered_far ok hs) a member) b hb

def remaining (f : CNF Nat) : CNF Nat := f.filter fun r => decide (2 < r.length)

def attempt (f : CNF Nat) : Option Bool :=
  let context := BinaryAffine.setup f
  let rows := remaining f
  if ordered context.2 rows then some (!possible (context.2,[]) rows) else none

def refute (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => BinaryAffine.refute f)

end CanonicalResidual.ProjectionWidth.ChoicePath

#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.viable_iff
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.selected_pairs
