import ResidualSemanticSupportTseitin

namespace CanonicalResidual.SemanticSupport

open Cslib Cslib.Logic.PL Finset

section Conjunction

variable {A : Type*}

def conjunction (scope : Finset A) (items : List (Fact A))
    (contained : ∀ p∈items, p.scope ⊆ scope) : Fact A where
  scope := scope
  holds a := ∀ p∈items, p.holds a
  equalOn same := by
    have point (p : Fact A) (hp : p∈items) :=
      p.equalOn (fun x hx => same x (contained p hp hx))
    exact ⟨fun all p hp => (point p hp).mp (all p hp),fun all p hp => (point p hp).mpr (all p hp)⟩

theorem derive_conjunction {input : Fact A → Prop} {k w : Nat} (two : 2 ≤ k)
    {scope : Finset A} (fits : scope.card ≤ w) (items : List (Fact A))
    (contained : ∀ p∈items, p.scope ⊆ scope) (proofs : ∀ p∈items, Derivation input k w p) :
    Derivation input k w (conjunction scope items contained) := by
  induction items with
  | nil =>
    refine .infer [] (Nat.zero_le _) fits (by simp) ?_
    intro _ _
    simp [conjunction]
  | cons head tail ih =>
    have tailScope (p : Fact A) (hp : p∈tail) : p.scope⊆scope :=
      contained p (List.mem_cons_of_mem _ hp)
    let rest := conjunction scope tail tailScope
    have headProof := proofs head List.mem_cons_self
    have tailProof : Derivation input k w rest := ih tailScope
      (fun p hp => proofs p (List.mem_cons_of_mem _ hp))
    refine .infer [head,rest] two fits ?_ ?_
    · intro q used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact headProof
      · exact tailProof
    · intro a valid p hp
      rcases List.mem_cons.mp hp with eq | found
      · subst p
        exact valid head (by simp)
      · exact valid rest (by simp) p found

end Conjunction

section Splitting

variable {A : Type*} [DecidableEq A]

private theorem derive_split_aux {input : Fact A → Prop} {k w : Nat} (two : 2 ≤ k)
    (fresh : Nat → A) (j : Nat) (first : Literal A) (tail : Clause A)
    (wide : (first::tail).length ≤ w)
    (all : ∀ c∈Clause.splitAux fresh j first tail, Derivation input k w (clauseFact c)) :
    Derivation input k w (clauseFact (first::tail)) := by
  fun_induction Clause.splitAux fresh j first tail with
  | case1 j first b c d tail ih =>
    let left := clauseFact ([first,b,(fresh j,true)] : Clause A)
    let right := clauseFact (((fresh j,false)::c::d::tail) : Clause A)
    have one : Derivation input k w left := all _ List.mem_cons_self
    have restFits : ((fresh j,false)::c::d::tail).length ≤ w := by
      simp only [List.length_cons] at wide ⊢
      omega
    have next : Derivation input k w right :=
      ih restFits (fun r hr => all r (List.mem_cons_of_mem _ hr))
    refine .infer [left,right] two ((clause_width _).trans wide) ?_ ?_
    · intro p used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact one
      · exact next
    · intro a valid
      have h₁ := valid left (by simp)
      have h₂ := valid right (by simp)
      change Clause.eval a [first,b,(fresh j,true)]=true at h₁
      change Clause.eval a ((fresh j,false)::c::d::tail)=true at h₂
      change Clause.eval a (first::b::c::d::tail)=true
      rw [Clause.eval_cons,Clause.eval_cons]
      rw [Clause.eval_cons] at h₂
      cases bit : a (fresh j)
      · simpa [Clause.eval_cons,Literal.eval,bit,Bool.or_eq_true] using
          (show first.eval a=true ∨ b.eval a=true ∨ Clause.eval a (c::d::tail)=true from by
            have pick : first.eval a=true ∨ b.eval a=true := by
              simpa [Clause.eval_cons,Literal.eval,bit,Bool.or_eq_true] using h₁
            exact pick.imp_right Or.inl)
      · have fruit : Clause.eval a (c::d::tail)=true := by
          simpa [Literal.eval,bit] using h₂
        simp [fruit]
  | case2 => exact all _ (by simp)

theorem derive_split_clause {f : CNF A} {k w : Nat} (two : 2 ≤ k) (three : 3 ≤ w)
    {r : Clause A} (used : r∈f) (fits : r.length ≤ w) :
    Derivation (ClauseInputs f.to3CNF) k w (clauseFact (r.relabel Sum.inl)) := by
  obtain ⟨i,hi,row⟩ := List.mem_iff_getElem.mp used
  have atIndex : (r,i)∈f.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,row⟩)
  let fresh := fun j : Nat => (Sum.inr (i,j) : A ⊕ (Nat × Nat))
  have derived (p : Clause (A ⊕ (Nat × Nat)))
      (hp : p∈Clause.split3 fresh 0 (r.relabel Sum.inl)) :
      Derivation (ClauseInputs f.to3CNF) k w (clauseFact p) :=
    .input ⟨p,List.mem_flatMap.mpr ⟨(r,i),atIndex,hp⟩,rfl⟩
      ((clause_width p).trans ((Clause.length_le_three_of_mem_split3 fresh 0 (r.relabel Sum.inl) p hp).trans three))
  cases r with
  | nil => exact derived [] (by simp [Clause.split3,Clause.relabel])
  | cons head tail =>
    have bound : (Clause.relabel (Sum.inl : A → A ⊕ (Nat × Nat)) (head::tail)).length ≤ w := by
      simpa only [Clause.length_relabel] using fits
    exact derive_split_aux two fresh 0 _ _ bound derived

end Splitting

section Vertex

variable {A : Type*}

def parityFact (scope : Finset A) (rhs : Bool) : Fact A where
  scope := scope
  holds a := parityOn scope a=rhs
  equalOn same := by rw [parityOn_congr same]

variable {E : Type*} [DecidableEq E]

abbrev SplitName (E : Type*) := E ⊕ (Nat × Nat)

def inlEmbedding : E ↪ SplitName E := ⟨Sum.inl,Sum.inl_injective⟩

omit [DecidableEq E] in
theorem parityOn_inl (s : Finset E) (a : SplitName E → Bool) :
    parityOn (s.map inlEmbedding) a=parityOn s (a ∘ Sum.inl) := by
  simp only [parityOn_eq_sum,Finset.sum_map,inlEmbedding,Function.Embedding.coeFn_mk,Function.comp_apply]

private theorem parity_clause_scope {s : Finset E} {b : Bool} {r : Clause E}
    (used : r∈CNF.parityOnEq s b) : clauseScope (r.relabel Sum.inl) ⊆ s.map inlEmbedding := by
  obtain ⟨y,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq used
  intro x hx
  simpa [clauseScope,Clause.exclude,Clause.relabel,List.map_map,Function.comp_def,Finset.mem_map,inlEmbedding] using hx

theorem derive_parity {f : CNF E} {k w : Nat} (two : 2 ≤ k) (three : 3 ≤ w)
    (s : Finset E) (fits : s.card ≤ w) (b : Bool) (source : CNF.parityOnEq s b ⊆ f) :
    Derivation (ClauseInputs f.to3CNF) k w (parityFact (s.map inlEmbedding) b) := by
  let rows := CNF.parityOnEq s b
  let scope := s.map inlEmbedding
  let items : List (Fact (SplitName E)) := rows.map (fun r => clauseFact (r.relabel Sum.inl))
  have inside (p : Fact (SplitName E)) (used : p∈items) : p.scope⊆scope := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact parity_clause_scope hr
  have rowProof (p : Fact (SplitName E)) (used : p∈items) :
      Derivation (ClauseInputs f.to3CNF) k w p := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact derive_split_clause two three (source hr) ((CNF.length_of_mem_parityOnEq hr).le.trans fits)
  have width : scope.card ≤ w := by simpa only [scope,Finset.card_map] using fits
  let combined := conjunction scope items inside
  have witness : Derivation (ClauseInputs f.to3CNF) k w combined :=
    derive_conjunction two width items inside rowProof
  refine .infer [combined] (by change 1 ≤ k; omega) width ?_ ?_
  · intro p used
    obtain rfl := List.mem_singleton.mp used
    exact witness
  · intro a known
    have all := known combined (by simp)
    change parityOn scope a=b
    rw [parityOn_inl]
    apply (CNF.eval_parityOnEq_eq_true_iff ..).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have hit := all (clauseFact (r.relabel Sum.inl)) (List.mem_map_of_mem hr)
    simpa only [clauseFact,Clause.eval_relabel] using hit

end Vertex

end CanonicalResidual.SemanticSupport
