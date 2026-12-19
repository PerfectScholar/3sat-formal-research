import ResidualAffinePhaseMaskCollectiveDenialSweep

/-! A rank bound exposes a half-denial in any genuinely three-witness cover. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered deny deny_exact worlds mem_worlds nonempty_worlds bad)
open DenialRank (RankAtLeast)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin pin_exact)
open PairHalf (holds_cons)

def CoverThree (F : Equations) (c d e : Row) : Prop :=
  ∀ a : Assignment, F.Holds a → c.eval a = false ∨ d.eval a = false ∨ e.eval a = false

def HasCover (F : Equations) (f : CNF Nat) : Prop :=
  CollectiveDenial.HasCover F f ∨ ∃ c ∈ f, ∃ d ∈ f, ∃ e ∈ f, CoverThree F c d e

theorem hasCover_mono {F : Equations} {f g : CNF Nat} (sub : f ⊆ g) :
    HasCover F f → HasCover F g := by
  rintro (pair | ⟨c,hc,d,hd,e,he,all⟩)
  · exact Or.inl (CollectiveDenial.hasCover_mono sub pair)
  · exact Or.inr ⟨c,sub hc,d,sub hd,e,sub he,all⟩

private theorem capacity {s : Finset Nat} {F : Equations} {f : CNF Nat} {r : Nat} (scope : Covered s F)
    (names : ∀ c ∈ f, Covered s (deny c)) (ranks : ∀ c ∈ f, RankAtLeast F c r) :
    2^r * (AffineClauseVolume.rejected s F f).card ≤ f.length * (worlds s F).card := by
  induction f with
  | nil => simp [AffineClauseVolume.rejected]
  | cons c cs ih =>
    have head := DenialRank.bad_bound scope (names c List.mem_cons_self) (ranks c List.mem_cons_self)
    have rest := ih (fun d hd => names d (List.mem_cons_of_mem _ hd))
      (fun d hd => ranks d (List.mem_cons_of_mem _ hd))
    rw [DenialRank.rejected_cons,List.length_cons,Nat.succ_mul cs.length]
    refine (Nat.mul_le_mul_left (2^r)
      (Finset.card_union_le (bad s F c) (AffineClauseVolume.rejected s F cs))).trans ?_
    rw [Nat.mul_add]
    omega

theorem full_cover_lower {F : Equations} {f : CNF Nat} (r : Nat) (live : XORSAT.Satisfiable F)
    (ranks : ∀ c ∈ f, RankAtLeast F c r) (cover : ∀ a : Assignment, F.Holds a → f.eval a = false) :
    2^r ≤ f.length := by
  classical
  let key : AffineRows.Eqn := ⟨[],false⟩
  let s := (XORSAT.labels (key::F ++ f.flatMap deny)).toFinset
  obtain ⟨board,_,seen⟩ := DenialRank.scope F f key
  have same : AffineClauseVolume.rejected s F f = worlds s F := by
    ext a
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h =>
      Finset.mem_filter.mpr ⟨h,cover _ (mem_worlds.mp h)⟩⟩
  have bound : 2^r * (AffineClauseVolume.rejected s F f).card ≤ f.length * (worlds s F).card := capacity board seen ranks
  rw [same] at bound
  exact Nat.le_of_mul_le_mul_right bound (Finset.card_pos.mpr ((nonempty_worlds board).mpr live))

theorem has_small_pivot {F : Equations} {f : CNF Nat} (r : Nat) (live : XORSAT.Satisfiable F)
    (few : f.length < 2^(r+1)) (cover : ∀ a : Assignment, F.Holds a → f.eval a = false) :
    ∃ c ∈ f, XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length ≤ r := by
  by_contra missing
  have ranks (c : Row) (used : c ∈ f) : RankAtLeast F c (r+1) := by
    intro can
    by_contra! small
    exact missing ⟨c,used,can,by omega⟩
  exact (Nat.not_le_of_lt few) (full_cover_lower (r+1) live ranks cover)

private theorem not_zero {F : Equations} {c : Row} (proper : ¬ CollectiveDenial.Whole F c) :
    0 < (AffineRelativeBasis.select F (deny c)).length := by
  by_contra! zero
  have none := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
  apply proper
  intro a on
  apply (deny_exact ..).mp
  apply (AffineRelativeBasis.select_exact F (deny c) a on).mp
  simp [none,AffineSystem.Holds]

/-- Every genuine three-witness cover has a singleton representative whose true side is covered by two. -/
theorem select_pivot {F : Equations} {f : CNF Nat} (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c)
    (short : ¬ CollectiveDenial.HasCover F f)
    {c d e : Row} (hc : c ∈ f) (hd : d ∈ f) (he : e ∈ f) (cover : CoverThree F c d e) :
    ∃ p ∈ f, ∃ l : Literal Nat,
      MinimumClause.trim (SharedAffineDenialReplay.build F,p) = some [l] ∧
      CollectiveDenial.HasCover (pin l::F) f := by
  have live : XORSAT.Satisfiable F := Classical.byContradiction (fun no => short (Or.inl no))
  have full (a : Assignment) (on : F.Holds a) : CNF.eval a [c,d,e] = false := by
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_false_iff]
    exact cover a on
  have few : ([c,d,e] : CNF Nat).length < 2^(1+1) := by change 3 < 4; decide
  obtain ⟨p,present,denied,bound⟩ := has_small_pivot 1 live few full
  have listed : p ∈ f := by
    rcases (show p = c ∨ p = d ∨ p = e from by simpa using present) with rfl | rfl | rfl
    · exact hc
    · exact hd
    · exact he
  have proper : ¬ CollectiveDenial.Whole F p := fun whole => short (Or.inr (Or.inl ⟨p,listed,whole⟩))
  have lower := not_zero proper
  obtain ⟨l,hit⟩ := CollectiveDenial.trim_singleton_of_half (names p listed) ⟨denied,by omega⟩
  have pivotTrue (a : Assignment) (h : AffineSystem.Holds (pin l::F) a) : p.eval a = true := by
    obtain ⟨lit,base⟩ := (holds_cons ..).mp h
    have semantic := MinimumClause.trim_exact (names p listed) base
    simpa [hit,Clause.eval_cons,Clause.eval_nil,(pin_exact ..).mp lit] using semantic.symm
  refine ⟨p,listed,l,hit,Or.inr (Or.inr ?_)⟩
  rcases (show p = c ∨ p = d ∨ p = e from by simpa using present) with rfl | rfl | rfl
  · refine ⟨d,hd,e,he,fun a on => ?_⟩
    exact (cover a ((holds_cons ..).mp on).2).resolve_left (by simp [pivotTrue a on])
  · refine ⟨c,hc,e,he,fun a on => ?_⟩
    have rest := cover a ((holds_cons ..).mp on).2
    simpa [pivotTrue a on] using rest
  · refine ⟨c,hc,d,hd,fun a on => ?_⟩
    have rest := cover a ((holds_cons ..).mp on).2
    simpa [pivotTrue a on] using rest

theorem pivot_sound {F : Equations} {f : CNF Nat} {c : Row} {l : Literal Nat}
    (used : c ∈ f) (reads : ∀ a : Assignment, F.Holds a → l.eval a = c.eval a)
    (child : CollectiveDenial.HasCover (pin l::F) f) : HasCover F f := by
  have project (a : Assignment) (base : F.Holds a) (yes : c.eval a = true) : AffineSystem.Holds (pin l::F) a :=
    (holds_cons ..).mpr ⟨(pin_exact ..).mpr ((reads a base).trans yes),base⟩
  rcases child with dead | one | two
  · refine Or.inl (Or.inr (Or.inl ⟨c,used,fun a base => ?_⟩))
    exact Bool.eq_false_iff.mpr (fun yes => dead ⟨a,project a base yes⟩)
  · obtain ⟨d,hd,full⟩ := one
    refine Or.inl (Or.inr (Or.inr ⟨c,used,d,hd,fun a base => ?_⟩))
    cases yes : c.eval a
    · exact Or.inl rfl
    · exact Or.inr (full a (project a base yes))
  · obtain ⟨d,hd,e,he,full⟩ := two
    refine Or.inr ⟨c,used,d,hd,e,he,fun a base => ?_⟩
    cases yes : c.eval a
    · exact Or.inl rfl
    · exact Or.inr (full a (project a base yes))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial
