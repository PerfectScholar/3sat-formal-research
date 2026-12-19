import ResidualPhaseChoiceLeafExact

namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL
open BinaryAffine (Lit blocked)

abbrev Domain := Clause Nat × Nat
abbrev Choice := Nat × Lit
abbrev Edge := Choice × Choice
abbrev Relation := List Edge
abbrev State := List Domain × Relation

def offer (r : Domain) (l : Lit) : Choice := (r.2,l)
def allowed (rel : Relation) (a b : Choice) : Bool :=
  rel.contains (a,b) && rel.contains (b,a)

theorem allowed_symm (rel : Relation) (a b : Choice) : allowed rel a b = allowed rel b a := by
  simp [allowed,Bool.and_comm]

def support (rel : Relation) (r : Domain) (b : Choice) : Bool :=
  r.1.any (fun a => allowed rel (offer r a) b)

def joint (rel : Relation) (r : Domain) (b c : Choice) : Bool :=
  r.1.any (fun a => allowed rel (offer r a) b && allowed rel (offer r a) c)

def touches (rel : Relation) (r s : Domain) : Bool :=
  r.1.any (fun a => s.1.any (fun b => !allowed rel (offer r a) (offer s b)))

def others (rows : List Domain) (r : Domain) : List Domain := rows.filter (fun s => s.2 != r.2)
def neighbors (rel : Relation) (r : Domain) (rows : List Domain) : List Domain :=
  rows.filter (touches rel r)

def restrict (rel : Relation) (r s : Domain) : Domain :=
  (s.1.filter (fun b => support rel r (offer s b)),s.2)

def between (p q : Domain) (b c : Choice) : Bool :=
  (b.1 == p.2 && c.1 == q.2) || (b.1 == q.2 && c.1 == p.2)

def keepEdge (rel : Relation) (r p q : Domain) (e : Edge) : Bool :=
  !between p q e.1 e.2 || joint rel r e.1 e.2

def cut (rel : Relation) (r : Domain) : List Domain → Relation
  | [p,q] => rel.filter (keepEdge rel r p q)
  | _ => rel

def contract (s : State) (r : Domain) : State :=
  let rest := others s.1 r
  (rest.map (restrict s.2 r),cut s.2 r (neighbors s.2 r rest))

def eligible (s : State) (r : Domain) : Bool :=
  decide ((neighbors s.2 r (others s.1 r)).length ≤ 2)

def pick (s : State) : Option Domain := s.1.find? (eligible s)
def emptyDomain (s : State) : Bool := s.1.any (fun d => d.1.isEmpty)
def advance (s : State) : State :=
  if emptyDomain s then s else (pick s).elim s (contract s)
def sweep (s : State) : State := advance^[s.1.length] s
def decideResidual (s : State) : Option Bool :=
  if emptyDomain s then some true else if s.1.isEmpty then some false else none

def options (rows : List Domain) : List Choice := rows.flatMap (fun d => d.1.map (offer d))
def initialRelation (table : CNF Nat) (pool : List Choice) : Relation :=
  pool.flatMap (fun a => (pool.filter (fun b => ChoicePath.compatible table a.2 b.2)).map (a,·))

def start (table : CNF Nat) (rows : CNF Nat) : State :=
  let domains := (ChoiceLeaf.trim table rows).zipIdx
  (domains,initialRelation table (options domains))

def run (table : CNF Nat) (rows : CNF Nat) : Option Bool :=
  if blocked table [] then some true else decideResidual (sweep (start table rows))
def attempt (f : CNF Nat) : Option Bool :=
  run (BinaryAffine.setup f).2 (ChoicePath.remaining f)
def refute (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ChoiceLeaf.refute f)

theorem restrict_sublist (rel : Relation) (r s : Domain) : (restrict rel r s).1.Sublist s.1 :=
  List.filter_sublist

theorem cut_sublist (rel : Relation) (r : Domain) (near : List Domain) : (cut rel r near).Sublist rel := by
  rcases near with _ | ⟨p,_ | ⟨q,_ | ⟨e,tail⟩⟩⟩
  · exact List.Sublist.refl _
  · exact List.Sublist.refl _
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem contract_length {s : State} {r : Domain} (live : r ∈ s.1) :
    (contract s r).1.length < s.1.length := by
  change ((others s.1 r).map (restrict s.2 r)).length < s.1.length
  rw [List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,live,by simp⟩

theorem advance_decreases {s : State} (progress : ¬ (emptyDomain s = true ∨ pick s = none)) :
    (advance s).1.length < s.1.length := by
  have noEmpty : emptyDomain s ≠ true := fun h => progress (Or.inl h)
  cases chosen : pick s with
  | none => exact (progress (Or.inr chosen)).elim
  | some r =>
    rw [advance,ite_eq_right noEmpty,chosen]
    exact contract_length (List.mem_of_find?_eq_some chosen)

theorem sweep_terminal (s : State) : emptyDomain (sweep s) = true ∨ pick (sweep s) = none := by
  have stable {t : State} (h : emptyDomain t = true ∨ pick t = none) (n : Nat) : advance^[n] t = t := by
    have one : advance t = t := by
      rcases h with empty | none
      · simp only [advance,empty,ite_true]
      · simp [advance,none]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,one]
  have limit (n : Nat) (t : State) (enough : t.1.length ≤ n) :
      emptyDomain (advance^[n] t) = true ∨ pick (advance^[n] t) = none := by
    induction n generalizing t with
    | zero =>
      have nil : t.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      exact Or.inr (by simp [pick,nil])
    | succ n ih =>
      by_cases fixed : emptyDomain t = true ∨ pick t = none
      · rwa [stable fixed]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have small := advance_decreases fixed; omega)
  exact limit _ _ le_rfl

theorem keepEdge_symm (rel : Relation) (r p q : Domain) (b c : Choice) :
    keepEdge rel r p q (b,c) = keepEdge rel r p q (c,b) := by
  have location : between p q b c = between p q c b := by
    unfold between
    rw [Bool.and_comm (c.1 == p.2) (b.1 == q.2),Bool.and_comm (c.1 == q.2) (b.1 == p.2)]
    exact Bool.or_comm ..
  have witness : joint rel r b c = joint rel r c b :=
    List.any_congr rfl (fun a => Bool.and_comm ..)
  change (!between p q b c || joint rel r b c) = (!between p q c b || joint rel r c b)
  rw [location,witness]

theorem allowed_filtered (rel : Relation) (r p q : Domain) (b c : Choice) :
    allowed (rel.filter (keepEdge rel r p q)) b c = true ↔
      allowed rel b c = true ∧ keepEdge rel r p q (b,c) = true := by
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,List.mem_filter]
  constructor
  · exact fun ⟨⟨h,k⟩,⟨h',_⟩⟩ => ⟨⟨h,h'⟩,k⟩
  · exact fun ⟨⟨h,h'⟩,k⟩ => ⟨⟨h,k⟩,⟨h',(keepEdge_symm rel r p q b c) ▸ k⟩⟩

theorem allowed_sublist {rel small : Relation} (sub : small.Sublist rel) {b c : Choice}
    (ok : allowed small b c = true) : allowed rel b c = true := by
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem] at ok ⊢
  exact ⟨sub.subset ok.1,sub.subset ok.2⟩

end CanonicalResidual.ProjectionWidth.ChoicePair

#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.sweep_terminal
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.allowed_filtered
