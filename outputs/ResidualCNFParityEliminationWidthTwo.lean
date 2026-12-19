import ResidualCNFParityEliminationSupportProjection

/-! Two parity tests per clause can express a three-literal clause with one private bit. -/
namespace CanonicalResidual.ParityElimination.WidthTwo

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

def rootName (v : Nat) : Nat := 2 * v

def localName (i : Nat) : Nat := 2 * i + 1

def rootLit (l : Literal Nat) : Literal Nat := (rootName l.1, l.2)

def single (l : Literal Nat) : ParityLiteral := ([l.1], l.2)

def different (l r : Literal Nat) : ParityLiteral :=
  (supportXor [l.1] [r.1], !(l.2 ^^ r.2))

def triple (i : Nat) (x y z : Literal Nat) : ParityCNF :=
  [[different (rootLit x) (rootLit y), different (rootLit y) (localName i, true)],
   [single (localName i, false), single (rootLit z)]]

private def test (a : Assignment) (l : ParityLiteral) : Bool := evalSupport l.1 a == l.2

@[simp] private theorem test_single (l : Literal Nat) (a : Assignment) :
    test a (single l) = l.eval a := by
  simp [test, single, evalSupport, Literal.eval]

@[simp] private theorem test_different (l r : Literal Nat) (a : Assignment) :
    test a (different l r) = (l.eval a ^^ r.eval a) := by
  change (evalSupport (supportXor [l.1] [r.1]) a == !(l.2 ^^ r.2)) = _
  rw [evalSupport_xor (by simp) (by simp)]
  simp only [evalSupport, Literal.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  generalize a l.1 = x
  generalize a r.1 = y
  cases x <;> cases y <;> cases l.2 <;> cases r.2 <;> rfl

private theorem root_eval {a b : Assignment} (agree : ∀ v, b (rootName v) = a v) (l : Literal Nat) :
    (rootLit l).eval b = l.eval a := by
  simp [rootLit, Literal.eval, agree]

private theorem triple_eval {a b : Assignment} (agree : ∀ v, b (rootName v) = a v)
    (i : Nat) (x y z : Literal Nat) :
    parityEval (triple i x y z) b =
      (((x.eval a ^^ y.eval a) || (y.eval a ^^ b (localName i))) &&
        (!b (localName i) || z.eval a)) := by
  change ((test b (different (rootLit x) (rootLit y)) ||
      (test b (different (rootLit y) (localName i, true)) || false)) &&
    ((test b (single (localName i, false)) || (test b (single (rootLit z)) || false)) && true)) = _
  simp only [Bool.or_false, Bool.and_true, test_single, test_different, root_eval agree]
  simp [Literal.eval]

private theorem gadget_forward (x y z : Bool) (sat : (x || y || z) = true) :
    let t := !(x || y)
    (((x ^^ y) || (y ^^ t)) && (!t || z)) = true := by
  cases x <;> cases y <;> cases z <;> simp at sat ⊢

private theorem gadget_backward (x y z t : Bool)
    (sat : (((x ^^ y) || (y ^^ t)) && (!t || z)) = true) : (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp at sat ⊢

def emit (p : Clause Nat × Nat) : ParityCNF :=
  if p.1.length = 3 then
    let fallback : Literal Nat := (0, false)
    triple p.2 (p.1[0]?.getD fallback) (p.1[1]?.getD fallback) (p.1[2]?.getD fallback)
  else [p.1.map (single ∘ rootLit)]

def localBit (c : Clause Nat) (a : Assignment) : Bool :=
  match c with
  | [x,y,_] => !(x.eval a || y.eval a)
  | _ => false

private theorem length_three {c : Clause Nat} (count : c.length = 3) :
    ∃ x y z, c = [x,y,z] := by
  match c with
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at count

private theorem plain_eval (c : Clause Nat) {a b : Assignment} (agree : ∀ v, b (rootName v) = a v) :
    parityEval [c.map (single ∘ rootLit)] b = c.eval a := by
  change ((c.map (single ∘ rootLit)).any (test b) && true) = _
  simp only [Bool.and_true, List.any_map, Function.comp_def, test_single, root_eval agree]
  rfl

theorem emit_forward (c : Clause Nat) (i : Nat) {a b : Assignment}
    (agree : ∀ v, b (rootName v) = a v) (privateBit : b (localName i) = localBit c a)
    (sat : c.eval a = true) : parityEval (emit (c,i)) b = true := by
  by_cases count : c.length = 3
  · obtain ⟨x,y,z,rfl⟩ := length_three count
    rw [show emit ([x,y,z],i) = triple i x y z by rfl, triple_eval agree, privateBit]
    apply gadget_forward
    simpa [Clause.eval, Bool.or_assoc] using sat
  · simpa only [emit, ite_eq_right count, plain_eval c agree] using sat

theorem emit_backward (c : Clause Nat) (i : Nat) {a b : Assignment}
    (agree : ∀ v, b (rootName v) = a v) (sat : parityEval (emit (c,i)) b = true) : c.eval a = true := by
  by_cases count : c.length = 3
  · obtain ⟨x,y,z,rfl⟩ := length_three count
    rw [show emit ([x,y,z],i) = triple i x y z by rfl, triple_eval agree] at sat
    simpa [Clause.eval, Bool.or_assoc] using gadget_backward _ _ _ _ sat
  · simpa only [emit, ite_eq_right count, plain_eval c agree] using sat

def encode (f : CNF Nat) : ParityCNF := f.zipIdx.flatMap emit

def extend (f : CNF Nat) (a : Assignment) : Assignment := fun v =>
  if v % 2 = 0 then a (v / 2) else localBit (f[v / 2]?.getD []) a

@[simp] theorem extend_root (f : CNF Nat) (a : Assignment) (v : Nat) : extend f a (rootName v) = a v := by
  simp only [extend, rootName, show (2*v)%2 = 0 by omega, show (2*v)/2 = v by omega, ↓reduceIte]

theorem extend_local (f : CNF Nat) (a : Assignment) {c : Clause Nat} {i : Nat}
    (seen : (c,i) ∈ f.zipIdx) : extend f a (localName i) = localBit c a := by
  have whereRow : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp seen
  simp [extend, localName, show (2*i+1)/2 = i by omega, whereRow]

theorem encode_forward (f : CNF Nat) (a : Assignment) (sat : f.eval a = true) :
    parityEval (encode f) (extend f a) = true := by
  apply List.all_eq_true.mpr
  intro row inBody
  obtain ⟨⟨c,i⟩, seen, inRow⟩ := List.mem_flatMap.mp inBody
  have satRow := (CNF.eval_eq_true_iff ..).mp sat c (List.fst_mem_of_mem_zipIdx seen)
  exact List.all_eq_true.mp (emit_forward c i (extend_root f a) (extend_local f a seen) satRow) row inRow

theorem encode_backward (f : CNF Nat) (a b : Assignment) (agree : ∀ v, b (rootName v) = a v)
    (sat : parityEval (encode f) b = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c inBody
  obtain ⟨i, whereRow⟩ := List.mem_iff_getElem?.mp inBody
  have used : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr whereRow
  apply emit_backward c i agree
  apply List.all_eq_true.mpr
  intro row inRow
  exact List.all_eq_true.mp sat row (List.mem_flatMap.mpr ⟨(c,i),used,inRow⟩)

theorem encode_exact (f : CNF Nat) (a : Assignment) :
    f.eval a = true ↔ ∃ b : Assignment, parityEval (encode f) b = true ∧ ∀ v, b (rootName v) = a v :=
  ⟨fun sat => ⟨extend f a, encode_forward f a sat, extend_root f a⟩,
    fun ⟨b,sat,agree⟩ => encode_backward f a b agree sat⟩

theorem encode_sat (f : CNF Nat) : (∃ b : Assignment, parityEval (encode f) b = true) ↔ f.Satisfiable :=
  ⟨fun ⟨b,sat⟩ => ⟨fun v => b (rootName v), encode_backward f _ b (fun _ => rfl) sat⟩,
    fun ⟨a,sat⟩ => ⟨extend f a, encode_forward f a sat⟩⟩

def Shape (f : ParityCNF) : Prop :=
  ∀ row ∈ f, row.length ≤ 2 ∧ ∀ l ∈ row, l.1.length ≤ 2 ∧ l.1.Nodup

private theorem different_shape (l r : Literal Nat) :
    (different l r).1.length ≤ 2 ∧ (different l r).1.Nodup := by
  refine ⟨?_, supportXor_nodup (by simp) (by simp)⟩
  unfold different supportXor
  rw [List.length_append]
  exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)

private theorem triple_shape (i : Nat) (x y z : Literal Nat) : Shape (triple i x y z) := by
  intro row inBody
  simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at inBody
  rcases inBody with rfl | rfl
  · refine ⟨by simp, ?_⟩
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> exact different_shape ..
  · refine ⟨by simp, ?_⟩
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> simp [single]

theorem encode_shape (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) : Shape (encode f) := by
  intro row inBody
  obtain ⟨⟨c,i⟩, seen, inRow⟩ := List.mem_flatMap.mp inBody
  by_cases count : c.length = 3
  · obtain ⟨x,y,z,rfl⟩ := length_three count
    exact triple_shape i x y z _ inRow
  · rw [show emit (c,i) = [c.map (single ∘ rootLit)] by simp [emit, count]] at inRow
    obtain rfl := List.mem_singleton.mp inRow
    have small := width c (List.fst_mem_of_mem_zipIdx seen)
    refine ⟨by simp only [List.length_map]; omega, ?_⟩
    intro l used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    simp [single]

end CanonicalResidual.ParityElimination.WidthTwo

#print axioms CanonicalResidual.ParityElimination.WidthTwo.encode_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.encode_shape
