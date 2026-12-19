import ResidualAffineHornRecovered

/-! Detach exact binary parity pairs left in the ordinary part by the unit-and-ternary extractor. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParityBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encEqn encSystem encNames)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

def mate (c : Clause Nat) : Clause Nat := c.map fun l => (l.1,!l.2)

def matched (p : CNF Nat × Clause Nat) : Bool :=
  decide (p.2.length = 2) && (p.1.contains (mate p.2) || p.1.contains (mate p.2).reverse)

def equation (c : Clause Nat) : Eqn :=
  let l := c.headD (0,false)
  let r := c.getD 1 (0,false)
  ⟨[l.1,r.1],!(l.2 ^^ r.2)⟩

private theorem equation_exact {c : Clause Nat} (width : c.length = 2) (a : Assignment) :
    (equation c).Holds a ↔ c.eval a = true ∧ (mate c).eval a = true := by
  rcases c with _ | ⟨l,_ | ⟨r,cs⟩⟩ <;> simp only [List.length_nil,List.length_cons] at width
  · omega
  · omega
  have empty : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cs
  obtain ⟨v,s⟩ := l
  obtain ⟨w,t⟩ := r
  cases h₁ : a v <;> cases h₂ : a w <;> cases s <;> cases t <;>
    simp [equation,mate,AffineEquation.Holds,Clause.eval_cons,Literal.eval,h₁,h₂,Bool.add_eq_xor]

private theorem reverse_exact (c : Clause Nat) (a : Assignment) : Clause.eval a c.reverse = true ↔ c.eval a = true := by
  simp only [Clause.eval_eq_true_iff,List.mem_reverse]

def rows (f : CNF Nat) : CNF Nat := f.filter fun c => matched (f,c)
def pending (f : CNF Nat) : CNF Nat := f.filter fun c => !matched (f,c)

private theorem split_exact (f : CNF Nat) (a : Assignment) :
    AffineSystem.Holds ((rows f).map equation) a ∧ (pending f).eval a = true ↔ f.eval a = true := by
  constructor
  · rintro ⟨H,C⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    cases hit : matched (f,c) with
    | false => exact (CNF.eval_eq_true_iff ..).mp C c (List.mem_filter.mpr ⟨hc,by simp [hit]⟩)
    | true =>
      have length := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
      exact ((equation_exact length a).mp (H _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc,hit⟩)))).1
  · intro model
    have read c hc := (CNF.eval_eq_true_iff ..).mp model c hc
    refine ⟨?_,(CNF.eval_eq_true_iff ..).mpr fun c hc => read c (List.mem_filter.mp hc).1⟩
    intro e he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    obtain ⟨seen,paired⟩ := List.mem_filter.mp hc
    obtain ⟨width,other⟩ := Bool.and_eq_true_iff.mp paired
    refine (equation_exact (of_decide_eq_true width) a).mpr ⟨read c seen,?_⟩
    rcases Bool.or_eq_true_iff.mp other with direct | reverse
    · exact read _ (List.contains_iff_mem.mp direct)
    · exact (reverse_exact _ _).mp (read _ (List.contains_iff_mem.mp reverse))

def detach (q : Query) : Query := ((q.1.1 ++ (rows q.1.2).map equation,pending q.1.2),q.2)

theorem detach_exact (q : Query) (a : Assignment) : original (detach q) a = original q a := by
  apply Bool.eq_iff_iff.mpr
  have aff : (q.1.1 ++ (rows q.1.2).map equation).Holds a ↔ q.1.1.Holds a ∧ AffineSystem.Holds ((rows q.1.2).map equation) a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  simp only [original,Bool.and_eq_true,AffineRows.test_exact,detach,aff,and_assoc,split_exact]

private theorem mate_poly : ComputableInPolyTime mate encRow encRow :=
  map ((fst encNat encBool).prod (bool_not.comp (snd encNat encBool)))

private theorem matched_poly : ComputableInPolyTime matched (encPair encCNF encRow) encBool := by
  let f := fst encCNF encRow
  let c := snd encCNF encRow
  let other := mate_poly.comp c
  have flipped := (listReverse encLit).comp other
  exact bool_and' (decide_eq' ((length_list encLit).comp c) (const 2))
    (bool_or' (contains f other) (contains f flipped))

private theorem equation_poly : ComputableInPolyTime equation encRow encEqn := by
  let l := headD (encA := encLit) (encL := encRow) (0,false)
  let r := listGetDWithInput (id' (encIn := encRow)) (const 1) (0,false)
  have vs := cons' l.fst' (cons' r.fst' (const ([] : List Nat)))
  exact encAffineEquation_mk_polyTime encNat vs (bool_not.comp (bool_xor.comp (l.snd'.prod r.snd')))

theorem detach_poly : ComputableInPolyTime detach encQuery encQuery := by
  let q := fst encResidual encNames
  let f := q.snd'
  have extracted : ComputableInPolyTime rows encCNF encCNF := filterWithInput
    (test := fun (f : CNF Nat) c => matched (f,c)) id' matched_poly
  have kept : ComputableInPolyTime pending encCNF encCNF := filterWithInput
    (test := fun (f : CNF Nat) c => !matched (f,c)) id' (bool_not.comp matched_poly)
  have found := (map equation_poly).comp (extracted.comp f)
  exact ((listAppend' q.fst' found).prod (kept.comp f)).prod (snd encResidual encNames)

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParityBinary

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParityBinary.detach_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParityBinary.detach_poly
