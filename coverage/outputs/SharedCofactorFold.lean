import CoverageWorkPlan

/-! A constructive local route to the three obligations in `CoverageWorkPlan`.
Factor common tails out of two guarded cofactors, then join only the two
private clauses. Neither a list of branches nor their full cross-product is
part of the output. A uniform finder for this structure is left open. -/
namespace CanonicalResidual.Coverage.SharedCofactorFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open ThreeGroupsOneException (Formula)

abbrev Parts := (Formula × Formula) × (Clause Nat × Clause Nat)
abbrev L := BatchBinary.encLit
abbrev R := BatchBinary.encRow
abbrev E := encPair (encPair encCNF encCNF) (encPair R R)

def guarded (x : Nat) (s : Bool) (f : Formula) : Formula := f.map ((x,s) :: ·)

def source (x : Nat) (p : Parts) : Formula :=
  p.1.1 ++ (guarded x true (p.1.2 ++ [p.2.1]) ++ guarded x false (p.1.2 ++ [p.2.2]))

def namesBefore (p : Parts) : Formula := p.1.1 ++ p.1.2 ++ [p.2.1,p.2.2]
def Clean (x : Nat) (p : Parts) : Prop := x ∉ (namesBefore p).vars

def join (p : Parts) : Clause Nat := (p.2.1 ++ p.2.2).dedup

def folded (p : Parts) : Formula := p.1.1 ++ p.1.2 ++ [join p]

theorem folded_poly : ComputableInPolyTime folded E encCNF := by
  let f := fst (encPair encCNF encCNF) (encPair R R)
  let c := snd (encPair encCNF encCNF) (encPair R R)
  have shared := listAppend' f.fst' f.snd'
  have resolve := (AutarkyProfile.dedup_poly L).comp (listAppend' c.fst' c.snd')
  exact listAppend' shared (cons' resolve (const (encOut := encCNF) []))

private theorem guard_eval (x : Nat) (s : Bool) (f : Formula) (a : Nat → Bool) :
    (guarded x s f).eval a = ((a x == s) || f.eval a) := by
  induction f with
  | nil => simp [guarded,CNF.eval_nil]
  | cons r f ih =>
    simp only [guarded,List.map_cons,CNF.eval_cons,Clause.eval_cons,Literal.eval] at *
    rw [ih]
    cases (a x == s) <;> simp

theorem source_eval (x : Nat) (p : Parts) (a : Nat → Bool) :
    (source x p).eval a = ((p.1.1.eval a && p.1.2.eval a) &&
      if a x then p.2.2.eval a else p.2.1.eval a) := by
  simp only [source,CNF.eval_append,guard_eval,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  cases a x <;> cases p.1.1.eval a <;> cases p.1.2.eval a <;>
    cases p.2.1.eval a <;> cases p.2.2.eval a <;> simp

private theorem eval_dedup (a : Nat → Bool) (r : Clause Nat) : Clause.eval a r.dedup = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,List.mem_dedup]

private theorem eval_append_clause (a : Nat → Bool) (l r : Clause Nat) :
    (l++r : Clause Nat).eval a = (l.eval a || r.eval a) := by
  induction l with
  | nil => simp [Clause.eval_nil]
  | cons x l ih => simp [Clause.eval_cons,ih,Bool.or_assoc]

theorem folded_eval (p : Parts) (a : Nat → Bool) :
    (folded p).eval a = ((p.1.1.eval a && p.1.2.eval a) && (p.2.1.eval a || p.2.2.eval a)) := by
  simp only [folded,join,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    eval_dedup,eval_append_clause]

private theorem folded_names (p : Parts) : (folded p).vars ⊆ (namesBefore p).vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  simp only [folded,List.mem_append,List.mem_singleton] at hr
  have earlier {r : Clause Nat} (h : r ∈ p.1.1 ++ p.1.2) (site : (v,b) ∈ r) :
      v ∈ (namesBefore p).vars := CNF.mem_vars.mpr ⟨r,List.mem_append_left _ h,b,site⟩
  rcases hr with (h | h) | rfl
  · exact earlier (List.mem_append_left _ h) hl
  · exact earlier (List.mem_append_right _ h) hl
  · simp only [join,List.mem_dedup,List.mem_append] at hl
    rcases hl with h | h
    · exact CNF.mem_vars.mpr ⟨p.2.1,List.mem_append_right _ (by simp),b,h⟩
    · exact CNF.mem_vars.mpr ⟨p.2.2,List.mem_append_right _ (by simp),b,h⟩

private theorem source_has_tail {x : Nat} {p : Parts} {r : Clause Nat} {l : Literal Nat}
    (hl : l ∈ r) (where_ : r ∈ p.1.2 ++ [p.2.1] ∨ r ∈ p.1.2 ++ [p.2.2]) :
    l.1 ∈ (source x p).vars := by
  rcases where_ with pos | neg
  · exact CNF.mem_vars.mpr ⟨(x,true)::r,List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := ((x,true)::·)) pos)),l.2,List.mem_cons_of_mem _ hl⟩
  · exact CNF.mem_vars.mpr ⟨(x,false)::r,List.mem_append_right _ (List.mem_append_right _
      (List.mem_map_of_mem (f := ((x,false)::·)) neg)),l.2,List.mem_cons_of_mem _ hl⟩

private theorem before_names_in_source (x : Nat) (p : Parts) :
    (namesBefore p).vars ⊆ (source x p).vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  simp only [namesBefore,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (h | h) | h | h
  · exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ h,b,hl⟩
  · exact source_has_tail hl (Or.inl (List.mem_append_left _ h))
  · exact source_has_tail (r := r) hl (Or.inl (List.mem_append_right _ (List.mem_singleton.mpr h)))
  · exact source_has_tail (r := r) hl (Or.inr (List.mem_append_right _ (List.mem_singleton.mpr h)))

/-- The lift chooses the pivot after reading the private positive-side
clause; assigning or retaining the pivot is not needed in the output. -/
def lift (x : Nat) (p : Parts) (a : Nat → Bool) : Nat → Bool :=
  Function.update a x (!p.2.1.eval a)

theorem lift_outside {x : Nat} {p : Parts} {a : Nat → Bool} {v : Nat} (other : v ≠ x) :
    lift x p a v = a v := Function.update_of_ne other _ _

theorem projection {x : Nat} {p : Parts} (clean : Clean x p) (a : Nat → Bool) :
    (folded p).eval a = true ↔ ∃ w : Nat → Bool, (∀ v, v ≠ x → w v = a v) ∧
      (source x p).eval w = true := by
  have sameFold (w : Nat → Bool) (preserve : ∀ v, v ≠ x → w v = a v) :
      (folded p).eval w = (folded p).eval a :=
    CNF.eval_congr (fun v seen => preserve v (fun eq => clean (eq ▸ folded_names p seen)))
  have project (w : Nat → Bool) (model : (source x p).eval w = true) :
      (folded p).eval w = true := by
    rw [source_eval,Bool.and_eq_true] at model
    rw [folded_eval,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨model.1,?_⟩
    cases h : w x
    · exact Or.inl (by simpa [h] using model.2)
    · exact Or.inr (by simpa [h] using model.2)
  constructor
  · intro yes
    let w := lift x p a
    have keep : (folded p).eval w = true := (sameFold w (fun _ => lift_outside)).trans yes
    have pivot : w x = !p.2.1.eval a := by simp [w,lift]
    have off : ∀ l ∈ p.2.1, l.1 ≠ x := by
      intro l hl eq
      apply clean
      exact eq ▸ CNF.mem_vars.mpr ⟨p.2.1,List.mem_append_right _ (by simp),l.2,hl⟩
    have left := Clause.eval_congr (σ := w) (τ := a) (c := p.2.1) (fun l hl => lift_outside (off l hl))
    refine ⟨w,fun _ => lift_outside,?_⟩
    rw [source_eval,pivot,← left]
    rw [folded_eval] at keep
    cases h : p.2.1.eval w <;> simp_all
  · rintro ⟨w,fit,yes⟩
    exact (sameFold w fit).symm.trans (project w yes)

theorem sat_exact {x : Nat} {p : Parts} (clean : Clean x p) :
    (folded p).Satisfiable ↔ (source x p).Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨w,_,hit⟩ := (projection clean a).mp h
    exact ⟨w,hit⟩
  · rintro ⟨w,h⟩
    exact ⟨w,(projection clean w).mpr ⟨w,fun _ _ => rfl,h⟩⟩

private theorem card_vars (f : Formula) : f.vars.toFinset.card = f.numVars := by
  have same : f.distinctVars.toFinset = f.vars.toFinset := by ext v; simp [CNF.mem_distinctVars]
  rw [← same,List.toFinset_card_of_nodup (CNF.nodup_distinctVars f),CNF.length_distinctVars]

theorem strict_rank {x : Nat} {p : Parts} (clean : Clean x p) :
    (folded p).numVars < (source x p).numVars := by
  have active : x ∈ (source x p).vars := by
    exact CNF.mem_vars.mpr ⟨(x,true)::p.2.1,List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := ((x,true)::·)) (List.mem_append_right _ (by simp)))),true,by simp⟩
  have sub : (folded p).vars.toFinset ⊆ (source x p).vars.toFinset.erase x := by
    intro v hv
    have old := folded_names p (List.mem_toFinset.mp hv)
    exact Finset.mem_erase.mpr ⟨fun eq => clean (eq ▸ old),
      List.mem_toFinset.mpr (before_names_in_source x p old)⟩
  have less := (Finset.card_le_card sub).trans_lt (Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr active))
  simpa only [card_vars] using less

private theorem clause_append_bits (a b : Clause Nat) :
    (R (a++b)).length = (R a).length+(R b).length := by
  change (encList L (a++b)).length = (encList L a).length+(encList L b).length
  rw [encList_append,List.length_append]

private theorem append_bits (a b : Formula) :
    (encCNF (a++b)).length = (encCNF a).length+(encCNF b).length := by
  change (encList R (a++b)).length = (encList R a).length+(encList R b).length
  rw [encList_append,List.length_append]

private theorem cons_bits (r : Clause Nat) (f : Formula) :
    (encCNF (r::f)).length = 2*(R r).length+1+(encCNF f).length := by
  change (encList R (r::f)).length = _ + (encList R f).length
  simp only [length_encList,List.map_cons,List.sum_cons]

private theorem single_bits (r : Clause Nat) : (encCNF [r]).length = 2*(R r).length+1 := by
  rw [cons_bits]
  rfl

private theorem guarded_bits (x : Nat) (s : Bool) (f : Formula) :
    (encCNF f).length ≤ (encCNF (guarded x s f)).length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change (encCNF (r::f)).length ≤ (encCNF (((x,s)::r)::guarded x s f)).length
    rw [cons_bits,cons_bits]
    have h := length_encList_sublist L (l₁ := r) (l₂ := (x,s)::r) (List.sublist_cons_self ..)
    change (R r).length ≤ (R ((x,s)::r)).length at h
    omega

theorem stored_bits (x : Nat) (p : Parts) :
    (encCNF (folded p)).length ≤ (encCNF (source x p)).length := by
  have positive := guarded_bits x true (p.1.2 ++ [p.2.1])
  have negative := guarded_bits x false (p.1.2 ++ [p.2.2])
  have row : (R (join p)).length ≤ (R p.2.1).length+(R p.2.2).length :=
    (length_encList_sublist L (List.dedup_sublist (p.2.1++p.2.2))).trans_eq (clause_append_bits ..)
  simp only [source,folded,append_bits,single_bits] at positive negative ⊢
  omega

/-- The supplied successful partition cannot hide an oversized auxiliary
state. Its binary representation is linear in the source representation. -/
theorem proposal_bits (x : Nat) (p : Parts) :
    (encPair encNat E (x,p)).length ≤ 11*(encCNF (source x p)).length + 5 := by
  have positive := guarded_bits x true (p.1.2 ++ [p.2.1])
  have negative := guarded_bits x false (p.1.2 ++ [p.2.2])
  have payload : (encCNF p.1.1).length ≤ (encCNF (source x p)).length ∧
      (encCNF p.1.2).length ≤ (encCNF (source x p)).length ∧
      (R p.2.1).length ≤ (encCNF (source x p)).length ∧
      (R p.2.2).length ≤ (encCNF (source x p)).length := by
    simp only [source,append_bits,single_bits] at positive negative ⊢
    omega
  have present : (x,true)::p.2.1 ∈ source x p := List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (f := ((x,true)::·)) (List.mem_append_right _ (by simp))))
  have lit : (L (x,true)).length ≤ (R ((x,true)::p.2.1)).length :=
    length_le_encList_of_mem L (by simp)
  have row : (R ((x,true)::p.2.1)).length ≤ (encCNF (source x p)).length :=
    length_le_encList_of_mem R present
  have pivot : (encNat x).length ≤ (encCNF (source x p)).length :=
    (length_le_encPair_left encNat encBool (x,true)).trans (lit.trans row)
  simp only [E,length_encPair]
  change 2*(encNat x).length+1+(2*(2*(encCNF p.1.1).length+1+(encCNF p.1.2).length)+1+
    (2*(R p.2.1).length+1+(R p.2.2).length)) ≤ _
  omega

/-- The paid shared-factor transition. `width` checks only the stored rows,
not all pairs of tails of the two branches. -/
theorem certified_step {x : Nat} {p : Parts} (clean : Clean x p)
    (keepWidth : ∀ r ∈ p.1.1 ++ p.1.2, r.length ≤ 3) (joinWidth : (join p).length ≤ 3) :
    (∀ a, (folded p).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v, v ≠ x → w v = a v) ∧ (source x p).eval w = true) ∧
    (folded p).numVars < (source x p).numVars ∧
    (encCNF (folded p)).length ≤ (encCNF (source x p)).length ∧
    ∀ r ∈ folded p, r.length ≤ 3 := by
  refine ⟨projection clean,strict_rank clean,stored_bits x p,?_⟩
  intro r seen
  rcases List.mem_append.mp seen with old | new
  · exact keepWidth r old
  · exact (List.mem_singleton.mp new).symm ▸ joinWidth

/-- A successful fold that stays in the fixed-point domain can use the
minimal-escape hypothesis immediately, without exploring two children. -/
theorem reached_from_minimal {cap x : Nat} {p : Parts}
    (m : CoverageBoxV2.MinimalOutside cap (source x p)) (clean : Clean x p)
    (fixed : ChoiceLearning.Fixed 1 (folded p)) : CoverageBoxV2.Reached cap (folded p) := by
  apply CoverageBoxV2.smaller_fixed_reached m _ fixed
  apply Prod.Lex.left
  exact strict_rank clean

inductive Folds : Nat → Formula → Formula → Prop
  | zero (f : Formula) : Folds 0 f f
  | next {n : Nat} {f : Formula} {x : Nat} {p : Parts}
      (past : Folds n f (source x p)) (clean : Clean x p) : Folds (n+1) f (folded p)

/-- Every successful prefix pays its full stored state out of the original
encoding, and there can be at most one step per original live variable. -/
theorem chain_budget {n : Nat} {f g : Formula} (h : Folds n f g) :
    (g.Satisfiable ↔ f.Satisfiable) ∧ g.numVars+n ≤ f.numVars ∧
      (encCNF g).length ≤ (encCNF f).length := by
  induction h with
  | zero => simp
  | next _ clean ih =>
    refine ⟨(sat_exact clean).trans ih.1,?_,(stored_bits _ _).trans ih.2.2⟩
    have rank := strict_rank clean
    have old := ih.2.1
    omega

def worked : Parts :=
  (([],[[(4,true),(5,true)],[(6,true),(7,false)]]), ([(1,true),(2,true)],[(1,true),(3,true)]))

def leftPrivate (p : Parts) : Formula := p.1.2 ++ [p.2.1]
def rightPrivate (p : Parts) : Formula := p.1.2 ++ [p.2.2]

/-- Neither branch entails the other. The single stored clause is a real
merge and not a choice to discard a duplicate or dominated branch. -/
theorem worked_incomparable :
    (∃ a : Nat → Bool, (leftPrivate worked).eval a = true ∧ (rightPrivate worked).eval a = false) ∧
    (∃ a : Nat → Bool, (rightPrivate worked).eval a = true ∧ (leftPrivate worked).eval a = false) := by
  exact ⟨⟨fun v => v == 2 || v == 4,by decide +kernel⟩,
    ⟨fun v => v == 3 || v == 4,by decide +kernel⟩⟩

theorem worked_result : folded worked =
    [[(4,true),(5,true)],[(6,true),(7,false)],[(2,true),(1,true),(3,true)]] := by
  decide +kernel

theorem worked_clean : Clean 0 worked := by
  unfold Clean
  decide +kernel

theorem worked_counts : (source 0 worked).length = 6 ∧ (folded worked).length = 3 ∧
    (folded worked).numVars+1 = (source 0 worked).numVars ∧
    (encCNF (folded worked)).length < (encCNF (source 0 worked)).length := by decide +kernel

end CanonicalResidual.Coverage.SharedCofactorFold

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.certified_step
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.folded_poly
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.chain_budget
