import ResidualTernaryPairFeedbackEntry
import ResidualTernaryControlFeedbackBarrier

/-! Binary feedback is trivial when every pair can realize any two prescribed bits. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.Unate (flip eval_flip)

def TwoPins (s : State) : Prop :=
  ∀ b ∈ s.2, ∀ c ∈ s.2, ∀ (x y : Nat) (a : Assignment),
    ∃ t : Assignment, t x = a x ∧ t y = a y ∧ Model b t ∧ Model c t

theorem test_names (r : Clause Nat) (short : r.length ≤ 2) :
    ∃ x y : Nat, ∀ l ∈ r, l.1 = x ∨ l.1 = y := by
  rcases r with _ | ⟨x,_ | ⟨y,ls⟩⟩
  · exact ⟨0,0,by simp⟩
  · exact ⟨x.1,x.1,by simp⟩
  · have empty : ls = [] := by simpa using short
    subst ls
    refine ⟨x.1,y.1,?_⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> simp

theorem twoPins_train_taut {s : State} (valid : CheckedInput s) (patch : TwoPins s)
    (base : ∀ a : Assignment, s.1.eval a = true) : ∀ a : Assignment, (train s).eval a = true := by
  have every (n : Nat) : ∀ a : Assignment, ((teach (plan s))^[n] (seed s)).eval a = true := by
    induction n with
    | zero =>
      intro a
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp (base a) r ((seed_mem valid.1).mp hr)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro a
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨listed,yes⟩ := List.mem_filter.mp hr
      rcases (admits_exact (rounds_binary s n) valid.2 r).mp yes with old | ⟨b,hb,c,hc,entails⟩
      · exact (CNF.eval_eq_true_iff ..).mp (ih a) r old
      · obtain ⟨x,y,scope⟩ := test_names r (catalog_mem.mp listed).1
        obtain ⟨t,hx,hy,first,second⟩ := patch b hb c hc x y a
        have eq : r.eval t = r.eval a :=
          Clause.eval_congr fun l hl => (scope l hl).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
        exact eq ▸ entails t (ih t) first second
  exact every _

theorem twoPins_singleton_residual {s : State} (valid : CheckedInput s) (patch : TwoPins s)
    (single : SingletonBank s) (base : ∀ a : Assignment, s.1.eval a = true) : (residual s).2 = s.2 := by
  apply List.filter_eq_self.mpr
  intro b hb
  have no : covered (train s) b ≠ true := by
    intro ok
    obtain ⟨bl,br⟩ := valid.2 b hb
    have every (a : Assignment) : Model b a :=
      (covered_exact (train_binary s) b).mp ok a (twoPins_train_taut valid patch base a)
    have short : SemanticJointPivot.Binary ([] : CNF Nat) := by simp [SemanticJointPivot.Binary]
    have summary' := summary_complete (f := []) (b := b) short bl br short
      (fun a => ⟨fun h => ⟨h,every a⟩,And.left⟩)
    obtain ⟨p,rfl,xy,xz,yz⟩ := single b hb
    rw [distinct_singleton_declines p xy xz yz] at summary'
    contradiction
  simp [Bool.eq_false_iff.mpr no]

abbrev namesOf (c : Clause Nat) : List Nat := c.map Prod.fst

abbrev Genuine (c : Clause Nat) : Prop := c.length = 3 ∧ (namesOf c).Nodup

abbrev LinearMeet (c d : Clause Nat) : Prop := ((namesOf c).filter fun v => (namesOf d).contains v).length ≤ 1

private theorem free_of_two {ns : List Nat} (wide : ns.length = 3) (nd : ns.Nodup) (x y : Nat) :
    ∃ v ∈ ns, v ≠ x ∧ v ≠ y := by
  classical
  by_contra missing
  have incl : ns ⊆ [x,y] := by
    intro v hv
    by_cases xeq : v = x
    · simp [xeq]
    by_cases yeq : v = y
    · simp [yeq]
    exact (missing ⟨v,hv,xeq,yeq⟩).elim
  have count := nd.length_le_of_subset incl
  rw [wide] at count
  simp at count

private theorem pin_mem_of_lone {ns : List Nat} (wide : ns.length = 3) (nd : ns.Nodup)
    {x y v : Nat} (lone : ∀ w ∈ ns, w ≠ x → w ≠ y → w = v) : x ∈ ns := by
  classical
  by_contra no
  have incl : ns ⊆ [y,v] := by
    intro w hw
    by_cases same : w = y
    · simp [same]
    · have xw : w ≠ x := fun h => no (h ▸ hw)
      simp [lone w hw xw same]
  have count := nd.length_le_of_subset incl
  rw [wide] at count
  simp at count

private theorem free_distinct {c d : Clause Nat} (hc : Genuine c) (hd : Genuine d)
    (meet : LinearMeet c d) (x y : Nat) :
    ∃ u ∈ namesOf c, ∃ v ∈ namesOf d, u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ u ≠ v := by
  classical
  have lenC : (namesOf c).length = 3 := by simpa using hc.1
  have lenD : (namesOf d).length = 3 := by simpa using hd.1
  by_contra missing
  obtain ⟨u,hu,ux,uy⟩ := free_of_two lenC hc.2 x y
  obtain ⟨v,hv,vx,vy⟩ := free_of_two lenD hd.2 x y
  have match' : u = v := by
    by_contra ne
    exact missing ⟨u,hu,v,hv,ux,uy,vx,vy,ne⟩
  subst v
  have aloneC (w) (hw : w ∈ namesOf c) (wx : w ≠ x) (wy : w ≠ y) : w = u := by
    by_contra ne
    exact missing ⟨w,hw,u,hv,wx,wy,vx,vy,ne⟩
  have aloneD (w) (hw : w ∈ namesOf d) (wx : w ≠ x) (wy : w ≠ y) : w = u := by
    by_contra ne
    exact missing ⟨u,hu,w,hw,ux,uy,wx,wy,Ne.symm ne⟩
  have xC := pin_mem_of_lone lenC hc.2 aloneC
  have xD := pin_mem_of_lone lenD hd.2 aloneD
  let overlap := (namesOf c).filter fun w => (namesOf d).contains w
  have uO : u ∈ overlap := List.mem_filter.mpr ⟨hu,List.contains_iff_mem.mpr hv⟩
  have xO : x ∈ overlap := List.mem_filter.mpr ⟨xC,List.contains_iff_mem.mpr xD⟩
  have nodup : ([u,x] : List Nat).Nodup := by simp [ux]
  have incl : ([u,x] : List Nat) ⊆ overlap := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact uO
    · exact xO
  have high := nodup.length_le_of_subset incl
  change overlap.length ≤ 1 at meet
  simp only [List.length_cons,List.length_nil] at high
  omega

private theorem hit {a : Assignment} {c : Clause Nat} {l : Literal Nat} (hl : l ∈ c) (on : l.eval a = true) :
    c.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp on⟩

theorem linear_pair_completes {c d : Clause Nat} (hc : Genuine c) (hd : Genuine d)
    (meet : LinearMeet c d) (x y : Nat) (a : Assignment) :
    ∃ t : Assignment, t x = a x ∧ t y = a y ∧ c.eval t = true ∧ d.eval t = true := by
  obtain ⟨i,hi,j,hj,ix,iy,jx,jy,apart⟩ := free_distinct hc hd meet x y
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hj
  let t := Function.update (Function.update a l.1 l.2) m.1 m.2
  refine ⟨t,?_,?_,hit hl ?_,hit hm ?_⟩
  · simp [t,Ne.symm ix,Ne.symm jx]
  · simp [t,Ne.symm iy,Ne.symm jy]
  · simp [t,Literal.eval,apart]
  · simp [t,Literal.eval]

theorem equal_pair_completes {c : Clause Nat} (hc : Genuine c) (x y : Nat) (a : Assignment) :
    ∃ t : Assignment, t x = a x ∧ t y = a y ∧ c.eval t = true ∧ c.eval t = true := by
  have len : (namesOf c).length = 3 := by simpa using hc.1
  obtain ⟨v,hv,vx,vy⟩ := free_of_two len hc.2 x y
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  let t := Function.update a l.1 l.2
  have good : c.eval t = true := hit hl (by simp [t,Literal.eval])
  exact ⟨t,by simp [t,Ne.symm vx],by simp [t,Ne.symm vy],good,good⟩

theorem opposite_pair_completes {c : Clause Nat} (hc : Genuine c) (x y : Nat) (a : Assignment) :
    ∃ t : Assignment, t x = a x ∧ t y = a y ∧ c.eval t = true ∧ Clause.eval t (c.map flip) = true := by
  classical
  have len : (namesOf c).length = 3 := by simpa using hc.1
  obtain ⟨v,hv,vx,vy⟩ := free_of_two len hc.2 x y
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  obtain ⟨w,hw,wl,_⟩ := free_of_two len hc.2 l.1 l.1
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
  let t := Function.update a l.1 (if Literal.eval a m then !l.2 else l.2)
  have kept : Literal.eval t m = Literal.eval a m := by simp [t,Literal.eval,wl]
  have flipped : Literal.eval t l = !(Literal.eval a m) := by
    have calculation (p q : Bool) : ((if p then !q else q) == q) = !p := by cases p <;> cases q <;> rfl
    simpa only [t,Literal.eval,Function.update_self] using calculation (Literal.eval a m) l.2
  refine ⟨t,by simp [t,Ne.symm vx],by simp [t,Ne.symm vy],?_⟩
  cases sign : Literal.eval a m
  · exact ⟨hit hl (by simp [flipped,sign]),hit (l := flip m) (List.mem_map_of_mem hm) (by simp [eval_flip,kept,sign])⟩
  · exact ⟨hit hm (kept.trans sign),hit (l := flip l) (List.mem_map_of_mem hl) (by simp [eval_flip,flipped,sign])⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise
