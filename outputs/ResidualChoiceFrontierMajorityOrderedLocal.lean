import ResidualChoiceFrontierMajorityTies

/-! Local constraints on all six ordered distinct triples of a three-value majority. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered

open Ties (Point admissible allowed_iff checked_iff chooseTie pointVote)

abbrev Triple (α : Type) := α × α × α

def reorder {α : Type} (i : Nat) (p : Triple α) : Triple α :=
  match i with
  | 0 => p
  | 1 => (p.1,p.2.2,p.2.1)
  | 2 => (p.2.1,p.1,p.2.2)
  | 3 => (p.2.1,p.2.2,p.1)
  | 4 => (p.2.2,p.1,p.2.1)
  | _ => (p.2.2,p.2.1,p.1)

def orientation (i : Nat) : Triple Value := reorder i (none,some false,some true)

def index : Triple Value → Nat
  | (none,some false,some true) => 0
  | (none,some true,some false) => 1
  | (some false,none,some true) => 2
  | (some false,some true,none) => 3
  | (some true,none,some false) => 4
  | _ => 5

def distinct (p : Triple Value) : Bool := p.1 != p.2.1 && p.1 != p.2.2 && p.2.1 != p.2.2

theorem index_small (p : Triple Value) : index p < 6 := by
  rcases p with ⟨(_ | (_ | _)),(_ | (_ | _)),(_ | (_ | _))⟩ <;> decide

theorem orientation_index {p : Triple Value} (h : distinct p = true) : orientation (index p) = p := by
  rcases p with ⟨(_ | (_ | _)),(_ | (_ | _)),(_ | (_ | _))⟩ <;> (first | contradiction | decide)

theorem index_orientation {i : Nat} (hi : i < 6) : index (orientation i) = i := by
  interval_cases i <;> decide

theorem orientation_distinct {i : Nat} (hi : i < 6) : distinct (orientation i) = true := by
  interval_cases i <;> decide

def call (op : Value → Value → Value → Value) (p : Triple Value) : Value :=
  op p.1 p.2.1 p.2.2

def repeated (p : Triple Value) : Value := call (chooseTie none) p

theorem majority_on_repeat (op : Operations) (v : Nat) {p : Triple Value} (h : distinct p = false) :
    call (op.apply v) p = repeated p := by
  rcases p with ⟨x,y,z⟩
  by_cases xy : x = y
  · subst y
    simp [call,repeated,chooseTie,op.left]
  by_cases xz : x = z
  · subst z
    simp [call,repeated,chooseTie,op.middle]
  have yz : y = z := by simpa [distinct,xy,xz] using h
  subst z
  simp [call,repeated,chooseTie,xy,op.right]

private theorem symmetric_repeat (k : Value) {p : Triple Value} (h : distinct p = false) :
    call (chooseTie k) p = repeated p :=
  majority_on_repeat (Ties.rule (fun _ => k)) 0 h

private theorem symmetric_distinct (k : Value) {p : Triple Value} (h : distinct p = true) :
    call (chooseTie k) p = k := by
  obtain ⟨x,y,z⟩ := p
  simp only [distinct,Bool.and_eq_true,bne_iff_ne] at h
  simp [call,chooseTie,h.1.1,h.1.2,h.2]

theorem majority_conservative (op : Operations) (v : Nat) (p : Triple Value) :
    call (op.apply v) p = p.1 ∨ call (op.apply v) p = p.2.1 ∨ call (op.apply v) p = p.2.2 := by
  cases h : distinct p
  · rw [majority_on_repeat op v h]
    rcases p with ⟨x,y,z⟩
    by_cases xy : x = y
    · simp [call,repeated,chooseTie,xy]
    by_cases xz : x = z
    · simp [call,repeated,chooseTie,xz]
    have yz : y = z := by simpa [distinct,xy,xz] using h
    simp [call,repeated,chooseTie,xz,yz]
  · obtain ⟨i,hi⟩ : ∃ i : Fin 6,orientation i = p :=
      ⟨⟨index p,index_small p⟩,orientation_index h⟩
    rw [← hi]
    fin_cases i <;>
      cases out : call (op.apply v) (orientation _) with
      | none => decide
      | some bit => cases bit <;> decide

def left (p : Triple Point) : Triple Value := (p.1.1,p.2.1.1,p.2.2.1)
def right (p : Triple Point) : Triple Value := (p.1.2,p.2.1.2,p.2.2.2)

def AllIn {α : Type} (rs : List α) (p : Triple α) : Prop :=
  p.1 ∈ rs ∧ p.2.1 ∈ rs ∧ p.2.2 ∈ rs

def pairTriples (a b : Triple Value) : Triple Point :=
  ((a.1,b.1),(a.2.1,b.2.1),(a.2.2,b.2.2))

def Compatible (rs : List Point) (i j : Nat) : Prop :=
  AllIn rs (pairTriples (orientation i) (orientation j))

def preserved (op : Operations) (u v : Nat) (rs : List Point) : Prop :=
  ∀ p,AllIn rs p → (call (op.apply u) (left p),call (op.apply v) (right p)) ∈ rs

def leftPermission (rs : List Point) (x : Value) : Prop :=
  ∀ p,AllIn rs p → distinct (left p) = true → distinct (right p) = false → (x,repeated (right p)) ∈ rs

def rightPermission (rs : List Point) (y : Value) : Prop :=
  ∀ p,AllIn rs p → distinct (left p) = false → distinct (right p) = true → (repeated (left p),y) ∈ rs

def MatchExists (rs : List Point) : Prop :=
  ∃ i < 6,∃ j < 6,Compatible rs i j

private theorem pairTriples_split (p : Triple Point) : pairTriples (left p) (right p) = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
  rfl

theorem compatible_of_two_distinct {rs : List Point} {p : Triple Point} (inRows : AllIn rs p)
    (dl : distinct (left p) = true) (dr : distinct (right p) = true) :
    Compatible rs (index (left p)) (index (right p)) := by
  simpa [Compatible,orientation_index dl,orientation_index dr,pairTriples_split] using inRows

private theorem two_common {p : Triple Value} (h : distinct p = false) :
    (repeated p = p.1 ∧ repeated p = p.2.1) ∨
    (repeated p = p.1 ∧ repeated p = p.2.2) ∨
    (repeated p = p.2.1 ∧ repeated p = p.2.2) := by
  rcases p with ⟨x,y,z⟩
  by_cases xy : x = y
  · simp [repeated,call,chooseTie,xy]
  by_cases xz : x = z
  · simp [repeated,call,chooseTie,xz]
  have yz : y = z := by simpa [distinct,xy,xz] using h
  simp [repeated,call,chooseTie,xz,yz]

theorem repeated_pair {rs : List Point} {p : Triple Point} (good : AllIn rs p)
    (dl : distinct (left p) = false) (dr : distinct (right p) = false) :
    (repeated (left p),repeated (right p)) ∈ rs := by
  have agrees {q : Point} (used : q ∈ rs) (ea : repeated (left p) = q.1)
      (eb : repeated (right p) = q.2) : (repeated (left p),repeated (right p)) ∈ rs := by
    have eq : (repeated (left p),repeated (right p)) = q := Prod.ext ea eb
    rwa [eq]
  have a := agrees good.1
  have b := agrees good.2.1
  have c := agrees good.2.2
  have hl := two_common dl
  have hr := two_common dr
  simp only [left,right] at hl hr
  tauto

theorem admissible_cases (rs : List Point) (p : Point) :
    p ∈ admissible rs ↔ leftPermission rs p.1 ∧ rightPermission rs p.2 ∧
      (MatchExists rs → p ∈ rs) := by
  rw [allowed_iff,checked_iff]
  have criterion :
      (∀ a ∈ rs,∀ b ∈ rs,∀ c ∈ rs,pointVote p a b c ∈ rs) ↔
      ∀ q,AllIn rs q →
        (call (chooseTie p.1) (left q),call (chooseTie p.2) (right q)) ∈ rs := by
    constructor
    · exact fun h q good => h q.1 good.1 q.2.1 good.2.1 q.2.2 good.2.2
    · exact fun h a ha b hb c hc => h (a,b,c) ⟨ha,hb,hc⟩
  rw [criterion]
  constructor
  · intro h
    refine ⟨fun q good dl dr => ?_,fun q good dl dr => ?_,?_⟩
    · simpa only [symmetric_distinct _ dl,symmetric_repeat _ dr] using h q good
    · simpa only [symmetric_repeat _ dl,symmetric_distinct _ dr] using h q good
    · rintro ⟨i,hi,j,hj,cert⟩
      have good := h (pairTriples (orientation i) (orientation j)) cert
      change (call (chooseTie p.1) (orientation i),call (chooseTie p.2) (orientation j)) ∈ rs at good
      simpa only [symmetric_distinct _ (orientation_distinct hi),
        symmetric_distinct _ (orientation_distinct hj)] using good
  · rintro ⟨allowL,allowR,allowPair⟩ q good
    cases dl : distinct (left q) <;> cases dr : distinct (right q)
    · simpa only [symmetric_repeat _ dl,symmetric_repeat _ dr] using repeated_pair good dl dr
    · simpa only [symmetric_repeat _ dl,symmetric_distinct _ dr] using allowR q good dl dr
    · simpa only [symmetric_distinct _ dl,symmetric_repeat _ dr] using allowL q good dl dr
    · have existsMatch : MatchExists rs := ⟨_,index_small _,_,index_small _,compatible_of_two_distinct good dl dr⟩
      simpa only [symmetric_distinct _ dl,symmetric_distinct _ dr] using allowPair existsMatch

private theorem reorder_to {p : Triple Value} (distinctP : distinct p = true) {i : Nat}
    (small : i < 6) : ∃ k : Fin 6,reorder k p = orientation i := by
  have finite (src target : Fin 6) : ∃ k : Fin 6,reorder k (orientation src) = orientation target := by
    fin_cases src <;> fin_cases target <;> decide +kernel
  rw [← orientation_index distinctP]
  exact finite ⟨index p,index_small p⟩ ⟨i,small⟩

private theorem reorder_allIn {α : Type} {rs : List α} {p : Triple α} (h : AllIn rs p) (k : Fin 6) :
    AllIn rs (reorder k p) := by
  fin_cases k <;> simp [AllIn,reorder] at h ⊢ <;> tauto

private theorem reorder_left (k : Fin 6) (p : Triple Point) : left (reorder k p) = reorder k (left p) := by
  fin_cases k <;> rfl

private theorem reorder_right (k : Fin 6) (p : Triple Point) : right (reorder k p) = reorder k (right p) := by
  fin_cases k <;> rfl

private theorem reorder_distinct (k : Fin 6) (p : Triple Value) :
    distinct (reorder k p) = distinct p := by
  rcases p with ⟨(_ | (_ | _)),(_ | (_ | _)),(_ | (_ | _))⟩ <;> fin_cases k <;> decide

private theorem reorder_repeat (k : Fin 6) (p : Triple Value) :
    distinct p = false → repeated (reorder k p) = repeated p := by
  rcases p with ⟨(_ | (_ | _)),(_ | (_ | _)),(_ | (_ | _))⟩ <;> fin_cases k <;> decide

theorem preserved_permissions {op : Operations} {u v : Nat} {rs : List Point}
    (valid : preserved op u v rs) {i j : Nat} (hi : i < 6) (hj : j < 6) :
    leftPermission rs (call (op.apply u) (orientation i)) ∧
      rightPermission rs (call (op.apply v) (orientation j)) := by
  constructor
  · intro q good dl dr
    obtain ⟨k,eq⟩ := reorder_to dl hi
    have found := valid (reorder k q) (reorder_allIn good k)
    rw [reorder_left,reorder_right,eq,majority_on_repeat op v ((reorder_distinct k _).trans dr),
      reorder_repeat k _ dr] at found
    exact found
  · intro q good dl dr
    obtain ⟨k,eq⟩ := reorder_to dr hj
    have found := valid (reorder k q) (reorder_allIn good k)
    rw [reorder_left,reorder_right,eq,majority_on_repeat op u ((reorder_distinct k _).trans dl),
      reorder_repeat k _ dl] at found
    exact found

theorem compatible_covers_left {rs : List Point} (matching : MatchExists rs) {i : Nat}
    (small : i < 6) : ∃ j < 6,Compatible rs i j := by
  obtain ⟨x,hx,y,hy,cert⟩ := matching
  obtain ⟨k,eq⟩ := reorder_to (orientation_distinct hx) small
  let p := reorder k (pairTriples (orientation x) (orientation y))
  have good : AllIn rs p := reorder_allIn cert k
  have cl : left p = orientation i := (reorder_left k _).trans eq
  have dr : distinct (right p) = true := by
    change distinct (right (reorder k _)) = true
    rw [reorder_right,reorder_distinct]
    exact orientation_distinct hy
  have n := compatible_of_two_distinct good (cl.symm ▸ orientation_distinct small) dr
  rw [cl,index_orientation small] at n
  exact ⟨_,index_small _,n⟩

theorem compatible_covers_right {rs : List Point} (matching : MatchExists rs) {j : Nat}
    (small : j < 6) : ∃ i < 6,Compatible rs i j := by
  obtain ⟨x,hx,y,hy,cert⟩ := matching
  obtain ⟨k,eq⟩ := reorder_to (orientation_distinct hy) small
  let p := reorder k (pairTriples (orientation x) (orientation y))
  have good : AllIn rs p := reorder_allIn cert k
  have cr : right p = orientation j := (reorder_right k _).trans eq
  have dl : distinct (left p) = true := by
    change distinct (left (reorder k _)) = true
    rw [reorder_left,reorder_distinct]
    exact orientation_distinct hx
  have n := compatible_of_two_distinct good dl (cr.symm ▸ orientation_distinct small)
  rw [cr,index_orientation small] at n
  exact ⟨_,index_small _,n⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered
