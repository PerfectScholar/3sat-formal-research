import ResidualSemanticSupportBudget
import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime

namespace CanonicalResidual.SemanticSupport

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM Finset Function

section Formulas

variable {E : Type*} [DecidableEq E]

def clauseScope (r : Clause E) : Finset E := (r.map Prod.fst).toFinset

theorem clause_width (r : Clause E) : (clauseScope r).card≤r.length := by
  simpa only [clauseScope,List.length_map] using List.toFinset_card_le (r.map Prod.fst)

private theorem clause_eval_eq (r : Clause E) {a b : E → Bool}
    (agree : ∀ x∈clauseScope r, a x=b x) : r.eval a=r.eval b := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  have atVar (l : Literal E) (hl : l∈r) := agree l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hl))
  exact ⟨fun ⟨l,hl,ok⟩ => ⟨l,hl,(atVar l hl).symm.trans ok⟩,
    fun ⟨l,hl,ok⟩ => ⟨l,hl,(atVar l hl).trans ok⟩⟩

def clauseFact (r : Clause E) : Fact E where
  scope := clauseScope r
  holds a := r.eval a=true
  equalOn agree := by rw [clause_eval_eq r agree]

def ClauseInputs (f : CNF E) (p : Fact E) : Prop := ∃ r∈f, p=clauseFact r

def splitRead (f : CNF E) : E ⊕ (Nat × Nat) → Read E
  | .inl e => ⟨{e},fun a => a e,fun eq => eq e (mem_singleton_self e)⟩
  | .inr (i,j) =>
    let tail := (f.getD i []).drop (j+2)
    ⟨clauseScope tail,fun a => Clause.eval a tail,clause_eval_eq tail⟩

theorem readAssignment_split (f : CNF E) (a : E → Bool) :
    readAssignment (splitRead f) a=f.to3CNFAssignment a := by
  funext e
  rcases e with e | ⟨i,j⟩ <;> rfl

theorem splitRead_scope {f : CNF E} {spread : Nat} (positive : 1 ≤ spread)
    (width : ∀ r∈f,r.length ≤ spread) (x : E ⊕ (Nat × Nat)) :
    (splitRead f x).scope.card ≤ spread := by
  rcases x with e | ⟨i,j⟩
  · simpa [splitRead] using positive
  · have short : (f.getD i []).length ≤ spread := by
      rw [List.getD_eq_getElem?_getD]
      cases h : f[i]? with
      | none => simp
      | some r => exact width r (List.mem_of_getElem? h)
    have tail : ((f.getD i []).drop (j+2)).length ≤ (f.getD i []).length := by
      rw [List.length_drop]
      exact Nat.sub_le ..
    exact (clause_width _).trans (tail.trans short)

private theorem splitAux_lift {W : Type*} (fresh : Nat → W) (a : W → Bool) (j : Nat)
    (first : Literal W) (rest : Clause W)
    (reads : ∀ k, j≤k → a (fresh k)=Clause.eval a (rest.drop (k-j+1)))
    (source : Clause.eval a (first::rest)=true) :
    (Clause.splitAux fresh j first rest).eval a=true := by
  fun_induction Clause.splitAux fresh j first rest with
  | case1 j first b c d tail ih =>
    have current := reads j le_rfl
    simp only [Nat.sub_self,Nat.zero_add,List.drop_succ_cons,List.drop_zero] at current
    rw [CNF.eval_cons,Bool.and_eq_true]
    refine ⟨?_,ih (fun k hk => ?_) ?_⟩
    · simpa [Clause.eval_cons,Literal.eval,current,Bool.or_assoc] using source
    · rw [reads k (by omega),show k-j+1=(k-(j+1)+1)+1 by omega,List.drop_succ_cons]
    · cases h : Clause.eval a (c::d::tail)
      · simp [Clause.eval_cons,Literal.eval,current,h]
      · rw [Clause.eval_cons,h,Bool.or_true]
  | case2 => simpa using source

omit [DecidableEq E] in
theorem split_block_lifts {f : CNF E} {r : Clause E} {i : Nat} (atIndex : (r,i)∈f.zipIdx)
    {a : E → Bool} (source : r.eval a=true) :
    (Clause.split3 (fun j => Sum.inr (i,j)) 0 (r.relabel Sum.inl)).eval (f.to3CNFAssignment a)=true := by
  have index : f[i]?=some r := List.mem_zipIdx_iff_getElem?.mp atIndex
  have exactRow : f.getD i []=r := by simp [List.getD_eq_getElem?_getD,index]
  cases r with
  | nil => simp at source
  | cons first rest =>
    change (Clause.splitAux (fun j => Sum.inr (i,j)) 0 _ _).eval _=true
    apply splitAux_lift
    · intro j _
      rw [CNF.to3CNFAssignment_inr,exactRow,Nat.sub_zero]
      change Clause.eval a ((first::rest).drop (j+2)) =
        Clause.eval (f.to3CNFAssignment a) ((Clause.relabel Sum.inl rest).drop (j+1))
      rw [show (Clause.relabel Sum.inl rest).drop (j+1)=Clause.relabel Sum.inl (List.drop (j+1) rest)
        from (List.map_drop ..).symm,Clause.eval_relabel]
      rfl
    · change ((Clause.relabel Sum.inl (first::rest))).eval (f.to3CNFAssignment a)=true
      rw [Clause.eval_relabel]
      exact source

theorem split_poly {D : Type} (enc : D ↪ List Bool) :
    ComputableInPolyTime (CNF.to3CNF (V := D)) (encCNFOver enc)
      (encCNFOver (encSum enc (encPair encUnary encUnary))) :=
  CNF.isPolyTime_to3CNF enc

end Formulas

section Parities

open BitString

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def parityLaw (ends : E → Sym2 V) (charge : V → Bool) (v : V) (a : E → Bool) : Prop :=
  parityOn (Multigraph.incidence ends v) a=charge v

theorem parity_repair (ends : E → Sym2 V) (charge : V → Bool) :
    Repairable (parityLaw ends charge) (Multigraph.edgeCut ends) := by
  intro s e he
  obtain ⟨v,hv,w,hw,endsEq⟩ := Multigraph.mem_edgeCut.mp he
  refine ⟨v,hv,fun a model => ?_⟩
  have outside : w∉s := mem_compl.mp hw
  by_cases current : parityLaw ends charge v a
  · refine ⟨a,?_,fun _ _ => rfl⟩
    intro u hu
    by_cases same : u=v
    · simpa only [same] using current
    · exact model u (mem_erase.mpr ⟨same,hu⟩)
  · refine ⟨Function.update a e (!a e),?_,fun i hi => (Function.update_of_ne hi ..).symm⟩
    intro u hu
    unfold parityLaw at current ⊢
    rw [Tseitin.parityOn_incidence_update_not]
    simp only [Multigraph.mem_incidence_of_ends_eq endsEq]
    by_cases same : u=v
    · subst u
      have vw : v≠w := fun eq => outside (eq ▸ hv)
      cases x : parityOn (Multigraph.incidence ends v) a <;> cases y : charge v <;> simp_all
    · have ne : u≠w := fun eq => outside (eq ▸ hu)
      simp only [same,ne,or_self,false_and,decide_false,Bool.false_xor]
      exact model u (mem_erase.mpr ⟨same,hu⟩)

theorem split_origin {ends : E → Sym2 V} {charge : V → Bool} {p : Fact (E ⊕ (Nat × Nat))}
    (source : ClauseInputs (CNF.tseitinFormula ends charge).to3CNF p) :
    ∃ v, Implies (parityLaw ends charge) {v} (pull (splitRead (CNF.tseitinFormula ends charge)) p) := by
  obtain ⟨r,hr,rfl⟩ := source
  obtain ⟨⟨row,i⟩,present,contains⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,used⟩ := CNF.mem_tseitinFormula.mp (List.fst_mem_of_mem_zipIdx present)
  refine ⟨v,fun a model => ?_⟩
  have localLaw := (CNF.eval_parityOnEq_eq_true_iff ..).mpr (model v (mem_singleton_self _))
  have seed := (CNF.eval_eq_true_iff ..).mp localLaw row used
  have lifted := split_block_lifts present seed
  change r.eval (readAssignment (splitRead (CNF.tseitinFormula ends charge)) a)=true
  rw [readAssignment_split]
  exact (CNF.eval_eq_true_iff ..).mp lifted r contains

theorem split_budget {ends : E → Sym2 V} {charge : V → Bool} {scale degree fanIn width : Nat}
    (connected : (Multigraph.toSimpleGraph ends).Connected)
    (expand : ScaledExpansion (Multigraph.edgeCut ends) scale)
    (positive : 1 ≤ degree) (degrees : ∀ v, (Multigraph.incidence ends v).card ≤ degree)
    {p : Fact (E ⊕ (Nat × Nat))}
    (proof : Derivation (ClauseInputs (CNF.tseitinFormula ends charge).to3CNF) fanIn width p)
    (refutes : ∀ a, ¬p.holds a) :
    Fintype.card V≤(fanIn+1)*max 1 (scale*(width*degree)) := by
  apply refutation_budget (parity_repair ends charge) expand
    (splitRead_scope positive (fun r hr => CNF.length_le_of_mem_tseitinFormula degrees hr))
    (fun _ => split_origin) (fun _ hs => Tseitin.exists_forall_mem_parityOn_incidence_eq connected charge hs)
    proof refutes

end Parities

end CanonicalResidual.SemanticSupport
