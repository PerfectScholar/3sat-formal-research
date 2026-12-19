import ResidualAffinePhaseMaskThreeDenialGeometry

/-! At a dyadic coverage bound, every denial has the extremal rank and the denials partition the board. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered Apart deny deny_exact worlds mem_worlds nonempty_worlds bad)
open AffineRelativeBasis (holds_append)
open DenialRank (RankAtLeast)
open AffineClauseLearning (pin pin_exact)
open PairHalf (holds_cons)

def Covers (F : Equations) (g : CNF Nat) : Prop :=
  ∀ a : Assignment, F.Holds a → g.eval a = false

def HasCover (F : Equations) (f : CNF Nat) : Prop :=
  ThreeDenial.HasCover F f ∨ ∃ g : CNF Nat, g.length = 4 ∧ g ⊆ f ∧ Covers F g

theorem hasCover_mono {F : Equations} {f g : CNF Nat} (sub : f ⊆ g) :
    HasCover F f → HasCover F g := by
  rintro (old | ⟨p,sz,seen,cover⟩)
  · exact Or.inl (ThreeDenial.hasCover_mono sub old)
  · exact Or.inr ⟨p,sz,fun _ hc => sub (seen hc),cover⟩

private theorem full_capacity {s : Finset Nat} {F : Equations} {f : CNF Nat} {m : Nat}
    (unit : ∀ c ∈ f, m * (bad s F c).card ≤ (worlds s F).card) :
    m * (AffineClauseVolume.rejected s F f).card ≤ f.length * (worlds s F).card := by
  induction f with
  | nil => simp [AffineClauseVolume.rejected]
  | cons c cs ih =>
    have one := unit c List.mem_cons_self
    have rest := ih (fun d hd => unit d (List.mem_cons_of_mem _ hd))
    rw [DenialRank.rejected_cons,List.length_cons,Nat.succ_mul cs.length]
    refine (Nat.mul_le_mul_left m (Finset.card_union_le (bad s F c) (AffineClauseVolume.rejected s F cs))).trans ?_
    rw [Nat.mul_add]
    omega

private theorem equal_capacity {s : Finset Nat} {F : Equations} {f : CNF Nat} {m : Nat}
    (unit : ∀ c ∈ f, m * (bad s F c).card ≤ (worlds s F).card)
    (tight : m * (AffineClauseVolume.rejected s F f).card = f.length * (worlds s F).card) :
    ∀ c ∈ f, m * (bad s F c).card = (worlds s F).card := by
  induction f with
  | nil => simp
  | cons c cs ih =>
    have one := unit c List.mem_cons_self
    have tail (d : Row) (hd : d ∈ cs) := unit d (List.mem_cons_of_mem _ hd)
    have rest := full_capacity tail
    have union := Nat.mul_le_mul_left m (Finset.card_union_le (bad s F c) (AffineClauseVolume.rejected s F cs))
    rw [Nat.mul_add] at union
    rw [DenialRank.rejected_cons,List.length_cons,Nat.succ_mul cs.length] at tight
    have oneEq : m * (bad s F c).card = (worlds s F).card := by omega
    have restEq : m * (AffineClauseVolume.rejected s F cs).card = cs.length * (worlds s F).card := by omega
    intro d hd
    rcases List.mem_cons.mp hd with eq | found
    · simpa only [eq] using oneEq
    · exact ih tail restEq d found

theorem tight_partition {F : Equations} {f : CNF Nat} (r : Nat) (live : XORSAT.Satisfiable F)
    (size : f.length = 2^r) (atLeast : ∀ c ∈ f, RankAtLeast F c r) (full : Covers F f) :
    (∀ c ∈ f, XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = r) ∧
      f.Pairwise (Apart F) := by
  classical
  let e : AffineRows.Eqn := ⟨[],false⟩
  let s := (XORSAT.labels (e::F ++ f.flatMap deny)).toFinset
  obtain ⟨base,_,named⟩ := DenialRank.scope F f e
  have whole : AffineClauseVolume.rejected s F f = worlds s F := by
    ext a
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h =>
      Finset.mem_filter.mpr ⟨h,full _ (mem_worlds.mp h)⟩⟩
  have each : ∀ c ∈ f, 2^r * (bad s F c).card = (worlds s F).card := by
    apply equal_capacity (fun c hc => DenialRank.bad_bound base (named c hc) (atLeast c hc))
    rw [whole,size]
  have many : 0 < (worlds s F).card := Finset.card_pos.mpr ((nonempty_worlds base).mpr live)
  refine ⟨?_,(Crossing.uniform_full (s := s) (m := 2^r) (by positivity) size base named each).mp full⟩
  intro c hc
  have measure := each c hc
  rw [DenialRank.bad_eq_worlds] at measure
  have positive : 0 < (worlds s (deny c ++ F)).card := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at measure
    omega
  have living := (nonempty_worlds (DenialRank.covered_append (named c hc) base)).mp (Finset.card_pos.mp positive)
  have exactRank : 2^(AffineRelativeBasis.select F (deny c)).length * (worlds s (deny c ++ F)).card =
      (worlds s F).card := DenialRank.rank_volume base (named c hc) living
  have powers := Nat.eq_of_mul_eq_mul_right positive (exactRank.trans measure.symm)
  have inject : StrictMono (fun n : Nat => (2 : Nat)^n) := fun _ _ lt => Nat.pow_lt_pow_right (by decide) lt
  exact ⟨living,inject.injective powers⟩

theorem partition_covers {F : Equations} {f : CNF Nat} (r : Nat) (size : f.length = 2^r)
    (ranks : ∀ c ∈ f, XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = r)
    (disjoint : f.Pairwise (Apart F)) : Covers F f := by
  let e : AffineRows.Eqn := ⟨[],false⟩
  let s := (XORSAT.labels (e::F ++ f.flatMap deny)).toFinset
  obtain ⟨base,_,named⟩ := DenialRank.scope F f e
  have each (c : Row) (hc : c ∈ f) : 2^r * (bad s F c).card = (worlds s F).card := by
    rw [DenialRank.bad_eq_worlds,← (ranks c hc).2]
    exact DenialRank.rank_volume base (named c hc) (ranks c hc).1
  exact (Crossing.uniform_full (m := 2^r) (by positivity) size base named each).mpr disjoint

theorem three_of_small {F : Equations} {pool f : CNF Nat} (size : f.length ≤ 3) (sub : f ⊆ pool)
    (full : Covers F f) : ThreeDenial.HasCover F pool := by
  cases f with
  | nil =>
    exact Or.inl (Or.inl (fun ⟨a,on⟩ => Bool.false_ne_true (full a on).symm))
  | cons a rest =>
    have ha := sub (List.mem_cons_self : a ∈ a::rest)
    cases rest with
    | nil =>
      exact Or.inl (Or.inr (Or.inl ⟨a,ha,fun w on => by simpa [CNF.eval_cons,CNF.eval_nil] using full w on⟩))
    | cons b rest =>
      have hb := sub (List.mem_cons_of_mem _ (List.mem_cons_self : b ∈ b::rest))
      cases rest with
      | nil =>
        exact Or.inl (Or.inr (Or.inr ⟨a,ha,b,hb,fun w on => by
          simpa only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_false_iff] using full w on⟩))
      | cons c tail =>
        have empty : tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at size
          omega
        subst tail
        have hc := sub (by simp : c ∈ [a,b,c])
        exact Or.inr ⟨a,ha,b,hb,c,hc,fun w on => by
          simpa only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_false_iff] using full w on⟩

theorem pivot_child {F : Equations} {pool f : CNF Nat} {p : Row} {l : Literal Nat}
    (size : f.length = 4) (sub : f ⊆ pool) (full : Covers F f) (used : p ∈ f)
    (reads : ∀ a : Assignment, F.Holds a → l.eval a = p.eval a) : ThreeDenial.HasCover (pin l::F) pool := by
  classical
  obtain ⟨pre,post,eq⟩ := List.append_of_mem used
  subst f
  have few : (pre ++ post).length ≤ 3 := by simp only [List.length_append,List.length_cons] at size ⊢; omega
  have fromPool (r : Row) (hr : r ∈ pre ++ post) : r ∈ pool := by
    apply sub
    simp only [List.mem_append,List.mem_cons] at hr ⊢
    tauto
  refine three_of_small few fromPool ?_
  intro a on
  obtain ⟨onLit,base⟩ := (holds_cons ..).mp on
  have pTrue : p.eval a = true := (reads a base).symm.trans ((pin_exact ..).mp onLit)
  apply Bool.eq_false_iff.mpr
  intro both
  have yes : CNF.eval a (pre ++ p::post) = true := by
    simp only [CNF.eval_eq_true_iff,List.forall_mem_append,List.forall_mem_cons] at both ⊢
    exact ⟨both.1,pTrue,both.2⟩
  exact Bool.false_ne_true ((full a base).symm.trans yes)

theorem pivot_sound {F : Equations} {pool : CNF Nat} {p : Row} {l : Literal Nat}
    (used : p ∈ pool) (reads : ∀ a : Assignment, F.Holds a → l.eval a = p.eval a)
    (child : ThreeDenial.HasCover (pin l::F) pool) : HasCover F pool := by
  rcases child with short | ⟨c,hc,d,hd,e,he,all⟩
  · exact Or.inl (ThreeDenial.pivot_sound used reads short)
  · refine Or.inr ⟨[p,c,d,e],rfl,?_,?_⟩
    · intro r hr
      rcases (show r = p ∨ r = c ∨ r = d ∨ r = e from by simpa using hr) with rfl | rfl | rfl | rfl
      · exact used
      · exact hc
      · exact hd
      · exact he
    · intro a base
      simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_false_iff]
      cases val : p.eval a
      · exact Or.inl rfl
      · exact Or.inr (all a ((holds_cons ..).mpr ⟨(pin_exact ..).mpr ((reads a base).trans val),base⟩))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial
