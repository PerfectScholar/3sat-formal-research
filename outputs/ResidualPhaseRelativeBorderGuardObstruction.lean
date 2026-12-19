import ResidualPhaseRelativeBorderObstructionRun

/-! A complementary pair survives when every other clause touching it has a positive guard. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction

open Cslib.Logic.PL Cslib.Complexity
open HullSplit (row)
open Obstruction (kept_row row_group binary_width absorb_keeps)
open PhaseJoin.Cofactor.HornBlock.Orientation (decideHorn decideHorn_spec)

structure Protected (guards : List Nat) (i : Nat) (f : CNF Nat) : Prop where
  pos : row i true ∈ f
  neg : row i false ∈ f
  disjoint : ∀ v ∈ guards, v/3 ≠ i
  positive : ∀ r ∈ f, ∀ l ∈ r, l.1 ∈ guards → l.2 = true
  touch : ∀ r ∈ f, (∃ l ∈ r, l.1/3 = i) → r = row i true ∨ r = row i false ∨ ∃ v ∈ guards, (v,true) ∈ r

theorem Protected.restrict {guards : List Nat} {i v : Nat} {f : CNF Nat} (hold : Protected guards i f)
    (away : v/3 ≠ i) (b : Bool) (compatible : v ∈ guards → b = true) : Protected guards i (f.restrict v b) := by
  have kept {s : Bool} : ∀ l ∈ row i s, l.1 ≠ v := fun l hl eq => away (eq ▸ row_group hl)
  refine ⟨kept_row hold.pos kept b,kept_row hold.neg kept b,hold.disjoint,?_,?_⟩
  · intro r hr l hl on
    obtain ⟨p,hp,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact hold.positive p hp l (List.mem_filter.mp hl).1 on
  · intro r hr
    obtain ⟨p,hp,survives,rfl⟩ := CNF.mem_restrict.mp hr
    rintro ⟨l,hl,grp⟩
    have pair {sign : Bool} : (row i sign).filter (· ≠ (v,!b)) = row i sign :=
      List.filter_eq_self.mpr fun t ht => by simpa using
        (show t ≠ (v,!b) from fun eq => kept t ht (congrArg Prod.fst eq))
    rcases hold.touch p hp ⟨l,(List.mem_filter.mp hl).1,grp⟩ with rfl | rfl | ⟨h,on,present⟩
    · exact Or.inl pair
    · exact Or.inr (Or.inl pair)
    · refine Or.inr (Or.inr ⟨h,on,List.mem_filter.mpr ⟨present,?_⟩⟩)
      have diff : h ≠ v := by
        rintro rfl
        exact survives ((compatible on).symm ▸ present)
      simp [diff]

theorem Protected.restrictList {guards : List Nat} {i : Nat} {f : CNF Nat} (hold : Protected guards i f)
    (pins : Clause Nat) (away : ∀ l ∈ pins, l.1/3 ≠ i) (compatible : ∀ l ∈ pins, l.1 ∈ guards → l.2 = true) :
    Protected guards i (f.restrictList pins) := by
  induction pins generalizing f with
  | nil => exact hold
  | cons l ls ih =>
    exact ih (hold.restrict (away l List.mem_cons_self) l.2 (compatible l List.mem_cons_self))
      (fun t ht => away t (List.mem_cons_of_mem _ ht)) (fun t ht => compatible t (List.mem_cons_of_mem _ ht))

theorem Protected.propagate {guards : List Nat} {i : Nat} {f : CNF Nat} (hold : Protected guards i f) :
    Protected guards i f.unitPropagate := by
  have keep (fuel : Nat) (g : CNF Nat) (h : Protected guards i g) :
      Protected guards i (CNF.unitPropagateWithTrailAux fuel g).2 := by
    induction fuel generalizing g with
    | zero => exact h
    | succ n ih =>
      cases hit : g.findUnit? with
      | none => simpa [CNF.unitPropagateWithTrailAux,hit] using h
      | some l =>
        have unit := CNF.mem_of_findUnit?_eq_some hit
        have away : l.1/3 ≠ i := by
          intro grp
          rcases h.touch [l] unit ⟨l,List.mem_cons_self,grp⟩ with pair | pair | ⟨v,hv,occurs⟩
          · have len := congrArg List.length pair
            change 1 = 3 at len
            omega
          · have len := congrArg List.length pair
            change 1 = 3 at len
            omega
          · have eq : v = l.1 := congrArg Prod.fst (List.mem_singleton.mp occurs)
            exact h.disjoint _ hv (eq.symm ▸ grp)
        have next := h.restrict away l.2 (h.positive _ unit _ List.mem_cons_self)
        simpa [CNF.unitPropagateWithTrailAux,hit] using ih _ next
  exact keep f.length f hold

private theorem binary_model {guards : List Nat} {i : Nat} {f : CNF Nat} (hold : Protected guards i f)
    {a : Nat → Bool} (model : f.eval a = true) (bit : Bool) :
    (HornHull.binaryPart f).eval (fun v => if v∈guards then true else if v/3=i then bit else a v) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have inF := (List.mem_filter.mp hr).1
  by_cases meets : ∃ l ∈ r, l.1/3 = i
  · rcases hold.touch r inF meets with rfl | rfl | ⟨v,hv,hl⟩
    · have cap := binary_width f _ hr
      contradiction
    · have cap := binary_width f _ hr
      contradiction
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),hl,by simp [hv]⟩
  · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r inF)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    by_cases present : l.1∈guards
    · simp [present,hold.positive r inF l hl present]
    · simp [present,show l.1/3 ≠ i from fun eq => meets ⟨l,hl,eq⟩,yes]

private theorem row_blocked {guards : List Nat} {i : Nat} {f : CNF Nat} (hold : Protected guards i f)
    (a : Nat → Bool) (s : Bool) :
    (row i s).eval (fun v => if v∈guards then true else if v/3=i then !s else a v) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have value : l.2 = s := by
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl
  have outside : l.1 ∉ guards := fun h => hold.disjoint _ h (row_group hl)
  simp only [outside,ite_false,row_group hl,ite_true,value] at on
  cases s <;> contradiction

theorem query_pending {f : CNF Nat} {pins : Clause Nat} {guards : List Nat} {i : Nat}
    (hold : Protected guards i (HornHull.restrict f pins)) (sat : (HornHull.restrict f pins).Satisfiable) :
    HornHull.query f pins = none := by
  let h := HornHull.reduced f pins
  have safe : Protected guards i h := hold.propagate
  obtain ⟨a,model⟩ := (CNF.satisfiable_unitPropagate_iff _).mpr sat
  have bits : TwoSAT.solve (HornHull.binaryPart h) = true := (TwoSAT.solve_eq_true_iff_mem _).mpr
    ⟨binary_width h,_,binary_model safe model false⟩
  have pos := absorb_keeps safe.pos (binary_model safe model (!true)) (row_blocked safe a true)
  have neg := absorb_keeps safe.neg (binary_model safe model (!false)) (row_blocked safe a false)
  have blocked := HornHull.complementary_triples_obstruct_horn pos neg
  change (if TwoSAT.solve (HornHull.binaryPart h) then decideHorn (HornHull.absorb h) else some false) = none
  rw [ite_eq_left bits]
  cases answer : decideHorn (HornHull.absorb h) with
  | none => rfl
  | some bit => exact (blocked ((decideHorn_spec _ _).mp answer).1).elim

theorem trial_pending {f : CNF Nat} {guards : List Nat} {i v : Nat} (sat : f.Satisfiable)
    (hold : Protected guards i f) (away : v/3 ≠ i) (forced : ∀ a, f.eval a = true → v∈guards → a v = true) :
    HullSplit.trial f v = none := by
  have cannot (b : Bool) : HullSplit.branch f (v,b) ≠ some true := by
    intro hit
    obtain ⟨a,model,neg⟩ := (HullSplit.branch_exact hit).mp rfl
    have bit : a v = !b := by
      cases h : a v <;> cases b <;> simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]
    have childSat : (f.restrict v (!b)).Satisfiable := ⟨a,(CNF.eval_restrict_of_eq bit).trans model⟩
    have safe := hold.restrict away (!b) (fun on => bit.symm.trans (forced a model on))
    have notBinary : HullSplit.binary (f.restrict v (!b)) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      have small := (HullSplit.binary_iff _).mp yes _ safe.pos
      contradiction
    have pending : HornHull.query f [(v,b)] = none := by
      apply query_pending (guards := guards) (i := i) <;> rwa [Obstruction.restrict_single]
    simp [HullSplit.branch,Obstruction.restrict_single,notBinary,pending] at hit
  cases h : HullSplit.trial f v with
  | none => rfl
  | some b =>
    have yes : b = true := (HullSplit.trial_exact h).mpr sat
    subst b
    have n (s : Bool) : (HullSplit.branch f (v,s) == some true) = false :=
      Bool.eq_false_of_not_eq_true (fun eq => cannot s (beq_iff_eq.mp eq))
    unfold HullSplit.trial HullSplit.joinBits at h
    rw [n false,n true] at h
    split at h <;> simp_all

theorem classify_pending {p : HullSplit.Piece} {guards : List Nat} {i j : Nat} (sat : p.2.Satisfiable)
    (a : Protected guards i p.2) (b : Protected guards j p.2) (distinct : i ≠ j)
    (forces : ∀ v ∈ p.1, ∀ w, p.2.eval w = true → v∈guards → w v = true) : HullSplit.classify p = none := by
  have root : HornHull.query p.2 [] = none := by
    apply query_pending (guards := guards) (i := i) <;> rwa [Obstruction.restrict_empty]
  have all (v : Nat) (used : v∈p.1) : HullSplit.trial p.2 v = none := by
    by_cases h : v/3 = i
    · exact trial_pending sat b (fun eq => distinct (h.symm.trans eq)) (forces v used)
    · exact trial_pending sat a h (forces v used)
  have lacks (bit : Bool) : (p.1.map (HullSplit.trial p.2)).contains (some bit) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨v,hv,tested⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    rw [all v hv] at tested
    contradiction
  simp only [HullSplit.classify,root,Option.orElse_none,HullSplit.firstDecision,lacks,Bool.false_eq_true,ite_false]

end CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction
