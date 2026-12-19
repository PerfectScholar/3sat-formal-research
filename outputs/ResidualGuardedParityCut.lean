import ResidualGuardedParityPath

/-! Exact cut traces and a sound dominance rule for the exterior of a guarded path. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut

open Cslib.Logic.PL
open Cofactor (Assignment)

def scope (f : CNF Nat) : Finset Nat := f.vars.toFinset

theorem mem_scope {f : CNF Nat} {v : Nat} :
    v ∈ scope f ↔ ∃ c ∈ f, ∃ bit, (v,bit) ∈ c := by
  exact List.mem_toFinset.trans CNF.mem_vars

theorem scope_append (l r : CNF Nat) : scope (l ++ r) = scope l ∪ scope r := by
  ext v
  simp only [Finset.mem_union,mem_scope,List.mem_append]
  constructor
  · rintro ⟨c,h | h,b,lit⟩
    · exact .inl ⟨c,h,b,lit⟩
    · exact .inr ⟨c,h,b,lit⟩
  · rintro (⟨c,h,b,lit⟩ | ⟨c,h,b,lit⟩)
    · exact ⟨c,.inl h,b,lit⟩
    · exact ⟨c,.inr h,b,lit⟩

theorem scope_single_bound (c : Clause Nat) : (scope [c]).card ≤ c.length := by
  have eq : scope [c] = (c.map Prod.fst).toFinset := by
    ext v
    simp only [mem_scope,List.mem_singleton,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,rfl,p,h⟩
      exact ⟨(v,p),h,rfl⟩
    · rintro ⟨⟨v,p⟩,h,rfl⟩
      exact ⟨c,rfl,p,h⟩
  rw [eq]
  simpa only [List.length_map] using List.toFinset_card_le (c.map Prod.fst)

def Agree (s : Finset Nat) (a b : Assignment) : Prop := ∀ v ∈ s, a v = b v

def splice (s : Finset Nat) (a b : Assignment) : Assignment :=
  fun v => if v ∈ s then a v else b v

theorem eval_eq_of_agree (f : CNF Nat) {a b : Assignment} (h : Agree (scope f) a b) :
    f.eval a = f.eval b := by
  apply CNF.eval_congr
  intro v hv
  exact h v (List.mem_toFinset.mpr hv)

def Trace (f : CNF Nat) (s : Finset Nat) (a : Assignment) : Prop :=
  ∃ model : Assignment, Agree s model a ∧ f.eval model = true

def shared (l r : CNF Nat) : Finset Nat := scope l ∩ scope r

theorem cut_join (l r : CNF Nat) :
    (l ++ r).Satisfiable ↔ ∃ a : Assignment, Trace l (shared l r) a ∧ Trace r (shared l r) a := by
  constructor
  · rintro ⟨a,ok⟩
    rw [CNF.eval_append,Bool.and_eq_true] at ok
    exact ⟨a,⟨a,fun _ _ => rfl,ok.1⟩,⟨a,fun _ _ => rfl,ok.2⟩⟩
  · rintro ⟨a,⟨u,hu,left⟩,⟨v,hv,right⟩⟩
    let b := splice (scope l) u v
    have L : Agree (scope l) b u := fun x hx => by simp [b,splice,hx]
    have R : Agree (scope r) b v := by
      intro x hx
      by_cases h : x ∈ scope l
      · have both := Finset.mem_inter.mpr ⟨h,hx⟩
        simpa only [b,splice,ite_eq_left h] using (hu x both).trans (hv x both).symm
      · simp [b,splice,h]
    exact ⟨b,by rw [CNF.eval_append,eval_eq_of_agree l L,eval_eq_of_agree r R,left,right]; rfl⟩

theorem path_cut (l r : CNF Nat) (valid : ∀ c ∈ l ++ r, 0 < c.length ∧ c.length ≤ 3) :
    AffineClauseVolume.Satisfiable (encode (l ++ r)) ↔
      ∃ a : Assignment, Trace l (shared l r) a ∧ Trace r (shared l r) a :=
  (sat_iff _ valid).trans (cut_join l r)

/-- After shifting one clause across the cut, forget every name it no longer shares with the suffix. -/
theorem advance (past future : CNF Nat) (c : Clause Nat) (a : Assignment) :
    Trace (past ++ [c]) (shared (past ++ [c]) future) a ↔
      ∃ b : Assignment, Agree (shared (past ++ [c]) future) b a ∧
        Trace past (shared past (c :: future)) b ∧ CNF.eval b [c] = true := by
  constructor
  · rintro ⟨b,keep,ok⟩
    rw [CNF.eval_append,Bool.and_eq_true] at ok
    exact ⟨b,keep,⟨b,fun _ _ => rfl,ok.1⟩,ok.2⟩
  · rintro ⟨t,keep,⟨b,previous,ok⟩,row⟩
    let joint := shared past (c :: future) ∪ scope [c]
    let next := shared (past ++ [c]) future
    have suffix : scope (c :: future) = scope [c] ∪ scope future := scope_append [c] future
    have nextIn : next ⊆ joint := by
      intro x hx
      simp only [next,shared,scope_append,Finset.mem_inter,Finset.mem_union] at hx
      rcases hx.1 with old | new
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨old,by rw [suffix]; exact Finset.mem_union_right _ hx.2⟩)
      · exact Finset.mem_union_right _ new
    let out := splice joint t b
    have back : Agree (scope past) out b := by
      intro v hv
      by_cases h : v ∈ joint
      · have old : v ∈ shared past (c :: future) := by
          rcases Finset.mem_union.mp h with left | right
          · exact left
          · exact Finset.mem_inter.mpr ⟨hv,by rw [suffix]; exact Finset.mem_union_left _ right⟩
        simpa only [out,splice,ite_eq_left h] using (previous v old).symm
      · simp [out,splice,h]
    have here : Agree (scope [c]) out t := fun v hv => by
      simp [out,splice,show v ∈ joint from Finset.mem_union_right _ hv]
    refine ⟨out,fun v hv => ?_,?_⟩
    · simpa only [out,splice,ite_eq_left (nextIn hv)] using keep v hv
    · rw [CNF.eval_append,eval_eq_of_agree past back,eval_eq_of_agree [c] here,ok,row]
      rfl

theorem candidate_bound (past future : CNF Nat) (c : Clause Nat)
    (width : (shared past (c :: future)).card ≤ k) :
    Fintype.card (↥(shared past (c :: future) ∪ scope [c]) → Bool) ≤ 2 ^ (k+c.length) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  apply Nat.pow_le_pow_right (by decide)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add width (scope_single_bound c))

/-- Changing a boundary assignment may only turn an occurring suffix literal from false to true. -/
def Dominates (r : CNF Nat) (s : Finset Nat) (strong weak : Assignment) : Prop :=
  ∀ c ∈ r, ∀ l ∈ c, l.1 ∈ s → weak l.1 = l.2 → strong l.1 = l.2

theorem dominates_extend (r : CNF Nat) (s : Finset Nat) {strong weak : Assignment}
    (more : Dominates r s strong weak) : Trace r s weak → Trace r s strong := by
  rintro ⟨model,consistent,ok⟩
  let out := splice s strong model
  refine ⟨out,fun v hv => by simp [out,splice,hv],?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ok c hc)
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  by_cases h : l.1 ∈ s
  · simpa only [out,splice,ite_eq_left h] using more c hc l hl h ((consistent _ h).symm.trans yes)
  · simpa only [out,splice,ite_eq_right h] using yes

theorem prune (l r : CNF Nat) (kept : Assignment → Prop)
    (valid : ∀ a, kept a → Trace l (shared l r) a)
    (covers : ∀ a, Trace l (shared l r) a →
      ∃ b, kept b ∧ Dominates r (shared l r) b a) :
    (l ++ r).Satisfiable ↔ ∃ b, kept b ∧ Trace r (shared l r) b := by
  rw [cut_join]
  constructor
  · rintro ⟨a,h,runs⟩
    obtain ⟨b,hb,more⟩ := covers a h
    exact ⟨b,hb,dominates_extend r _ more runs⟩
  · rintro ⟨b,h,runs⟩
    exact ⟨b,valid b h,runs⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.path_cut
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.advance
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.candidate_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.prune
