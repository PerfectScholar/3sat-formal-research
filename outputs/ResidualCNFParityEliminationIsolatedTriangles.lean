import ResidualCNFParityEliminationSupportForestCNF

/-! Encode each 3-clause with a private triangle and three binary clauses of parity tests. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

def sourceName (v : Nat) : Nat := 4 * v

def port (i slot : Nat) : Nat := 4 * i + slot

def supports (i : Nat) : List (List Nat) :=
  [[port i 1,port i 2],[port i 2,port i 3],[port i 1,port i 3]]

def single (l : Literal Nat) : ParityLiteral := ([sourceName l.1],l.2)

def triple (i : Nat) (x y z : Literal Nat) : ParityCNF :=
  [[single x,([port i 1,port i 2],true)],
   [single y,([port i 2,port i 3],true)],
   [single z,([port i 1,port i 3],true)]]

private theorem triple_eval {a b : Assignment} (agree : ∀ v, b (sourceName v) = a v)
    (i : Nat) (x y z : Literal Nat) :
    parityEval (triple i x y z) b =
      ((x.eval a || (b (port i 1) ^^ b (port i 2))) &&
        ((y.eval a || (b (port i 2) ^^ b (port i 3))) &&
         (z.eval a || (b (port i 1) ^^ b (port i 3))))) := by
  simp [triple,single,parityEval,evalSupport,Literal.eval,agree,Bool.add_eq_xor]

theorem triangle_forward (x y z : Bool) (sat : (x || y || z) = true) :
    ((x || (false ^^ !x)) && ((y || (!x ^^ (x || y))) && (z || (false ^^ (x || y))))) = true := by
  cases x <;> cases y <;> cases z <;> simp at sat ⊢

theorem triangle_backward (x y z u v w : Bool)
    (sat : ((x || (u ^^ v)) && ((y || (v ^^ w)) && (z || (u ^^ w)))) = true) : (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> simp at sat ⊢
  cases u <;> cases v <;> cases w <;> simp_all

def emit (p : Clause Nat × Nat) : ParityCNF :=
  if p.1.length = 3 then
    let fallback : Literal Nat := (0,false)
    triple p.2 (p.1[0]?.getD fallback) (p.1[1]?.getD fallback) (p.1[2]?.getD fallback)
  else [p.1.map single]

def encode (f : CNF Nat) : ParityCNF := f.zipIdx.flatMap emit

private theorem length_three {c : Clause Nat} (size : c.length = 3) : ∃ x y z, c = [x,y,z] := by
  match c with
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at size

def portValue (c : Clause Nat) (a : Assignment) (slot : Nat) : Bool :=
  let x := Literal.eval a (c[0]?.getD (0,false))
  let y := Literal.eval a (c[1]?.getD (0,false))
  if slot = 1 then false else if slot = 2 then !x else x || y

def lift (f : CNF Nat) (a : Assignment) : Assignment := fun v =>
  if v % 4 = 0 then a (v / 4) else portValue (f[v / 4]?.getD []) a (v % 4)

private theorem lift_source (f : CNF Nat) (a : Assignment) (v : Nat) : lift f a (sourceName v) = a v := by
  simp only [lift,sourceName,show 4*v%4 = 0 by omega,show 4*v/4 = v by omega,↓reduceIte]

private theorem lift_port (f : CNF Nat) (a : Assignment) {c : Clause Nat} {i slot : Nat}
    (seen : (c,i) ∈ f.zipIdx) (positive : 0 < slot) (small : slot < 4) :
    lift f a (port i slot) = portValue c a slot := by
  have atIndex : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp seen
  simp [lift,port,show (4*i+slot)%4 = slot by omega,show (4*i+slot)/4 = i by omega,positive.ne',atIndex]

private theorem plain_eval {a b : Assignment} (agree : ∀ v, b (sourceName v) = a v) (c : Clause Nat) :
    parityEval [c.map single] b = c.eval a := by
  simp [parityEval,Clause.eval,List.any_map,Function.comp_def,single,evalSupport,agree]
  rfl

private theorem lift_row (f : CNF Nat) (a : Assignment) {c : Clause Nat} {i : Nat}
    (seen : (c,i) ∈ f.zipIdx) (sat : c.eval a = true) : parityEval (emit (c,i)) (lift f a) = true := by
  by_cases size : c.length = 3
  · obtain ⟨x,y,z,rfl⟩ := length_three size
    rw [show emit ([x,y,z],i) = triple i x y z by rfl,triple_eval (lift_source f a),
      lift_port f a seen (by decide : 0 < 1) (by decide : 1 < 4),
      lift_port f a seen (by decide : 0 < 2) (by decide : 2 < 4),
      lift_port f a seen (by decide : 0 < 3) (by decide : 3 < 4)]
    apply triangle_forward
    simpa [Clause.eval,Bool.or_assoc] using sat
  · simpa only [emit,ite_eq_right size,plain_eval (lift_source f a)] using sat

private theorem read_row {a b : Assignment} (agree : ∀ v, b (sourceName v) = a v)
    (c : Clause Nat) (i : Nat) (sat : parityEval (emit (c,i)) b = true) : c.eval a = true := by
  by_cases size : c.length = 3
  · obtain ⟨x,y,z,rfl⟩ := length_three size
    rw [show emit ([x,y,z],i) = triple i x y z by rfl,triple_eval agree] at sat
    simpa [Clause.eval,Bool.or_assoc] using triangle_backward _ _ _ _ _ _ sat
  · simpa only [emit,ite_eq_right size,plain_eval agree] using sat

theorem encode_exact (f : CNF Nat) (a : Assignment) : f.eval a = true ↔
    ∃ b : Assignment, parityEval (encode f) b = true ∧ ∀ v, b (sourceName v) = a v := by
  constructor
  · intro sat
    refine ⟨lift f a,List.all_eq_true.mpr ?_,lift_source f a⟩
    intro row used
    obtain ⟨⟨c,i⟩,seen,inRow⟩ := List.mem_flatMap.mp used
    have good := (CNF.eval_eq_true_iff ..).mp sat c (List.fst_mem_of_mem_zipIdx seen)
    exact List.all_eq_true.mp (lift_row f a seen good) row inRow
  · rintro ⟨b,sat,agree⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
    have seen : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atIndex
    apply read_row agree c i
    apply List.all_eq_true.mpr
    intro row inRow
    exact List.all_eq_true.mp sat row (List.mem_flatMap.mpr ⟨(c,i),seen,inRow⟩)

theorem encode_sat (f : CNF Nat) : (∃ b : Assignment, parityEval (encode f) b = true) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,sat⟩
    exact ⟨fun v => b (sourceName v),(encode_exact f _).mpr ⟨b,sat,fun _ => rfl⟩⟩
  · rintro ⟨a,sat⟩
    obtain ⟨b,holds,_⟩ := (encode_exact f a).mp sat
    exact ⟨b,holds⟩

def IsolatedSupports (f : ParityCNF) : Prop := ∀ row ∈ f, ∀ l ∈ row,
  (∃ v, l.1 = [sourceName v]) ∨ ∃ i, l.1 ∈ supports i

theorem ports_distinct {i j s t : Nat} (hs : 0 < s ∧ s < 4) (ht : 0 < t ∧ t < 4)
    (equal : port i s = port j t) : i = j ∧ s = t := by
  unfold port at equal
  omega

theorem port_not_source (i slot v : Nat) (valid : 0 < slot ∧ slot < 4) : port i slot ≠ sourceName v := by
  unfold port sourceName
  omega

private theorem singleton_scope (l : Literal Nat) : (∃ v, (single l).1 = [sourceName v]) := ⟨l.1,rfl⟩

private theorem triple_scope (i : Nat) (x y z : Literal Nat) : IsolatedSupports (triple i x y z) := by
  intro row used
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> intro l seen <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen <;>
    rcases seen with rfl | rfl
  all_goals first | exact Or.inl (singleton_scope _) | exact Or.inr ⟨i,by simp [supports]⟩

theorem encode_scope (f : CNF Nat) : IsolatedSupports (encode f) := by
  intro row used l seen
  obtain ⟨⟨c,i⟩,_,inRow⟩ := List.mem_flatMap.mp used
  by_cases size : c.length = 3
  · obtain ⟨x,y,z,rfl⟩ := length_three size
    exact triple_scope i x y z row inRow l seen
  · rw [show emit (c,i) = [c.map single] by simp [emit,size]] at inRow
    obtain rfl := List.mem_singleton.mp inRow
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp seen
    exact Or.inl (singleton_scope a)

theorem encode_shape (f : CNF Nat) (narrow : ∀ row ∈ f, row.length ≤ 3) : Shape (encode f) := by
  intro row used
  have width : row.length ≤ 2 := by
    obtain ⟨⟨c,i⟩,inCNF,inRow⟩ := List.mem_flatMap.mp used
    by_cases size : c.length = 3
    · obtain ⟨x,y,z,rfl⟩ := length_three size
      change row ∈ triple i x y z at inRow
      simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at inRow
      rcases inRow with rfl | rfl | rfl <;> simp
    · rw [show emit (c,i) = [c.map single] by simp [emit,size]] at inRow
      obtain rfl := List.mem_singleton.mp inRow
      have short := narrow c (List.fst_mem_of_mem_zipIdx inCNF)
      simp only [List.length_map]
      omega
  refine ⟨width,?_⟩
  intro l seen
  rcases encode_scope f row used l seen with ⟨v,same⟩ | ⟨i,inTriangle⟩
  · simp [same]
  · simp only [supports,List.mem_cons,List.not_mem_nil,or_false] at inTriangle
    rcases inTriangle with same | same | same <;> rw [same] <;>
      simp [show port i 1 ≠ port i 2 by unfold port; omega,
        show port i 2 ≠ port i 3 by unfold port; omega,
        show port i 1 ≠ port i 3 by unfold port; omega]

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.encode_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.encode_scope
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.encode_shape
