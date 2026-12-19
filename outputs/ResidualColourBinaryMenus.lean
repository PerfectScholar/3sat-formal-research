import ResidualColourTileKeys
import ResidualColourPairQuotient

/-! A prescribed list of at most two colours can be enforced by binary clauses. -/
namespace CanonicalResidual.ColourApexFold.BinaryMenus

open Cslib.Logic.PL Cslib.Complexity

abbrev Table := List (Nat × Edge)
abbrev Input := Graph × Table

def menuAt (slots : Table) (x : Nat) : Edge := TileKeys.lookup (0,0) slots x

def code (menu : Edge) (b : Bool) : Nat := (if b then menu.2 else menu.1) % 3

def colour (slots : Table) (x : Nat) (b : Bool) : Fin 3 :=
  ⟨code (menuAt slots x) b, Nat.mod_lt _ (by decide)⟩

def bits : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def forbidden (e : Edge) (b : Bool × Bool) : Clause Nat := [(e.1,!b.1),(e.2,!b.2)]

def collision (t : Table) (e : Edge) (b : Bool × Bool) : Bool :=
  code (menuAt t e.1) b.1 == code (menuAt t e.2) b.2

def edgeRows (t : Table) (e : Edge) : CNF Nat :=
  (bits.filter (collision t e)).map (forbidden e)

def compile (q : Input) : CNF Nat := q.1.2.flatMap (edgeRows q.2)

private theorem all_bits (b : Bool × Bool) : b ∈ bits := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem forbidden_eval (e : Edge) (b : Bool × Bool) (a : Nat → Bool) :
    (forbidden e b).eval a = true ↔ ¬ (a e.1 = b.1 ∧ a e.2 = b.2) := by
  rcases b with ⟨i,j⟩
  cases i <;> cases j <;> cases hx : a e.1 <;> cases hy : a e.2 <;>
    simp [forbidden,Clause.eval_cons,Literal.eval,hx,hy]

private theorem edge_exact (t : Table) (e : Edge) (a : Nat → Bool) :
    (edgeRows t e).eval a = true ↔ colour t e.1 (a e.1) ≠ colour t e.2 (a e.2) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro valid equal
    let b := (a e.1,a e.2)
    have clashes : collision t e b = true := beq_iff_eq.mpr (congrArg Fin.val equal)
    have present : forbidden e b ∈ edgeRows t e :=
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨all_bits b,clashes⟩,rfl⟩
    exact (forbidden_eval e b a).mp (valid _ present) ⟨rfl,rfl⟩
  · intro different row present
    obtain ⟨b,hit,rfl⟩ := List.mem_map.mp present
    have equal : colour t e.1 b.1 = colour t e.2 b.2 :=
      Fin.ext (beq_iff_eq.mp (List.mem_filter.mp hit).2)
    apply (forbidden_eval e b a).mpr
    rintro ⟨x,y⟩
    exact different (by rw [x,y]; exact equal)

theorem width (q : Input) : ∀ row ∈ compile q,row.length ≤ 2 := by
  intro r used
  obtain ⟨e,_,hit⟩ := List.mem_flatMap.mp used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact le_rfl

theorem clause_bound (q : Input) : (compile q).length ≤ 4*q.1.2.length := by
  have pieces (edges : List Edge) : (edges.flatMap (edgeRows q.2)).length ≤ 4*edges.length := by
    induction edges with
    | nil => simp
    | cons e rest ih =>
      have rows : (edgeRows q.2 e).length ≤ 4 := by
        rw [edgeRows,List.length_map]
        exact List.length_filter_le _ _
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact pieces _

theorem eval_exact {q : Input} (scope : PairQuotient.ScopedEdges q.1) (a : Nat → Bool) :
    (compile q).eval a = true ↔ Proper q.1 (fun v => colour q.2 v (a v)) := by
  rw [compile,CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro valid x _ y _ hit
    rcases adjacent_iff.mp hit with h | h
    · exact (edge_exact q.2 (x,y) a).mp (valid _ h)
    · exact ((edge_exact q.2 (y,x) a).mp (valid _ h)).symm
  · intro proper e listed
    have ⟨aIn,bIn⟩ := scope e listed
    exact (edge_exact ..).mpr (proper _ aIn _ bIn (adjacent_iff.mpr (.inl listed)))

def Respects (q : Input) (f : Nat → Fin 3) : Prop :=
  ∀ v ∈ q.1.1,f v = colour q.2 v false ∨ f v = colour q.2 v true

theorem compile_exact {q : Input} (scope : PairQuotient.ScopedEdges q.1) :
    (compile q).Satisfiable ↔ ∃ f,Proper q.1 f ∧ Respects q f := by
  constructor
  · rintro ⟨a,valid⟩
    refine ⟨fun v => colour q.2 v (a v),(eval_exact scope a).mp valid,?_⟩
    intro v _
    cases h : a v
    · exact .inl (congrArg (colour q.2 v) h)
    · exact .inr (congrArg (colour q.2 v) h)
  · rintro ⟨f,proper,allowed⟩
    let picks (v : Nat) := f v != colour q.2 v false
    have follows (v : Nat) (listed : v ∈ q.1.1) : colour q.2 v (picks v) = f v := by
      by_cases first : f v = colour q.2 v false
      · simp only [picks,first,bne_self_eq_false]
      · rw [show picks v = true from bne_iff_ne.mpr first]
        exact ((allowed v listed).resolve_left first).symm
    refine ⟨picks,(eval_exact scope picks).mpr ?_⟩
    intro x hx y hy hit
    change colour q.2 x (picks x) ≠ colour q.2 y (picks y)
    rw [follows x hx,follows y hy]
    exact proper x hx y hy hit

def solve (q : Input) : Bool := TwoSAT.solve (compile q)

theorem solve_exact {q : Input} (scope : PairQuotient.ScopedEdges q.1) :
    solve q = true ↔ ∃ f,Proper q.1 f ∧ Respects q f :=
  ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (width _))).trans (compile_exact scope)

end CanonicalResidual.ColourApexFold.BinaryMenus
