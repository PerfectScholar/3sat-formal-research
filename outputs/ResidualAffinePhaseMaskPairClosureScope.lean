import ResidualAffinePhaseMaskPairClosure

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open SharedXORFactors
open AffineClauseVolume (opposite)

def linkRow (p : Literal Nat × Literal Nat) : Eqn :=
  AffineWidthTwo.negate (AffineUnion.link (opposite p.1,opposite p.2))

def links (ls : Row) : Equations := ls.flatMap fun l => ls.map fun k => linkRow (l,k)

def pool (f : CNF Nat) : Equations := RankOneClosure.pool f ++ links (f.flatMap id)

theorem pool_mono {f g : CNF Nat} (h : f ⊆ g) : pool f ⊆ pool g := by
  intro e he
  rcases List.mem_append.mp he with single | pair
  · exact List.mem_append_left _ (RankOneClosure.pool_mono h single)
  · have lits : f.flatMap id ⊆ g.flatMap id := by
      intro l hl
      obtain ⟨c,hc,found⟩ := List.mem_flatMap.mp hl
      exact List.mem_flatMap.mpr ⟨c,h hc,found⟩
    obtain ⟨l,hl,rest⟩ := List.mem_flatMap.mp pair
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp rest
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,lits hl,List.mem_map_of_mem (lits hk)⟩)

private theorem build_scope {F G : Equations} {c d : Row} (found : build F c d = some G)
    {e : Eqn} (he : e ∈ G) :
    (∃ l ∈ term c, e = AffineClauseLearning.pin l) ∨
    (∃ l ∈ term d, e = AffineClauseLearning.pin l) ∨
    (∃ l ∈ term c, ∃ k ∈ term c, e = AffineUnion.link (l,k)) := by
  unfold build AffineUnion.pair at found
  dsimp only at found
  split at found
  · cases found
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact Or.inr (Or.inl ⟨l,hl,rfl⟩)
  · split at found
    · cases found
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨l,hl,rfl⟩
    · split at found
      · cases choice : (term c).find? (fun l => !AffineUnion.forces ((F,term d),l)) with
        | none => simp [choice] at found
        | some k =>
          have eq : AffineUnion.emit (((F,term d),k),term c) = G := by simpa [choice] using found
          rw [← eq] at he
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
          by_cases force : AffineUnion.forces ((F,term d),l) = true
          · exact Or.inl ⟨l,hl,by simp [force]⟩
          · exact Or.inr (Or.inr ⟨l,hl,k,List.mem_of_find?_eq_some choice,by simp [force]⟩)
      · cases found

private theorem negate_pin (l : Literal Nat) :
    AffineWidthTwo.negate (AffineClauseLearning.pin (opposite l)) = AffineClauseLearning.pin l := by
  obtain ⟨n,b⟩ := l
  cases b <;> rfl

theorem inspect_scope {F : Equations} {f : CNF Nat} {c d : Row} {e : Eqn}
    (hc : c ∈ f) (hd : d ∈ f) (found : inspect (F,(c,d)) = some e) : e ∈ pool f := by
  cases good : ready (F,(c,d)) with
  | false => simp [inspect,good] at found
  | true =>
    cases board : build F c d with
    | none => simp [inspect,good,board] at found
    | some G =>
      cases pick : AffineFrameRankOne.one (F,G) with
      | none => simp [inspect,good,board,complement,pick] at found
      | some row =>
        have eq : AffineWidthTwo.negate row = e := by simpa [inspect,good,board,complement,pick] using found
        subst e
        have pins {r : Row} (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ term r) :
            AffineWidthTwo.negate (AffineClauseLearning.pin l) ∈ pool f := by
          obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hl
          rw [negate_pin]
          exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨r,hr,hs⟩))))
        rcases (AffineFrameRankOne.one_spec pick).1 with empty | orig
        · rcases row with ⟨ns,b⟩
          change ns = [] at empty
          subst ns
          apply List.mem_append_left
          cases b <;> simp [RankOneClosure.pool,AffineUnitPropagation.available,AffineWidthTwo.negate]
        · rcases build_scope board orig with ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩ | ⟨l,hl,k,hk,rfl⟩
          · exact pins hc hl
          · exact pins hd hl
          · obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
            obtain ⟨k',hk',rfl⟩ := List.mem_map.mp hk
            exact List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨l',List.mem_flatMap.mpr ⟨c,hc,hl'⟩,
                List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c,hc,hk'⟩)⟩)

theorem step_scope (q : Query) : (step q).1 ⊆ q.1 ++ pool q.2 := by
  intro e he
  cases hit : advance q with
  | none => exact List.mem_append_left _ (by simpa [step,hit] using he)
  | some r =>
    have hr : e ∈ r.1 := by simpa [step,hit] using he
    rcases advance_cases hit with ⟨rfl,_⟩ | ⟨h,found,rfl⟩
    · change e ∈ RankOneClosure.extracted (RankOneClosure.tagged q) ++ q.1 at hr
      rcases List.mem_append.mp hr with new | old
      · exact List.mem_append_right _ (List.mem_append_left _ (RankOneClosure.extracted_scope q new))
      · exact List.mem_append_left _ old
    · rcases List.mem_cons.mp hr with rfl | old
      · obtain ⟨left,right,got⟩ := select_spec found
        exact List.mem_append_right _ (inspect_scope left right got)
      · exact List.mem_append_left _ old

theorem rounds_scope (q : Query) (i : Nat) :
    (step^[i] q).1 ⊆ q.1 ++ pool q.2 ∧ (step^[i] q).2.Sublist q.2 ∧
      (step^[i] q).1.length + (step^[i] q).2.length ≤ q.1.length + q.2.length := by
  induction i with
  | zero => exact ⟨fun _ h => List.mem_append_left _ h,List.Sublist.refl _,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_,(step_sublist _).trans ih.2.1,(step_total _).trans ih.2.2⟩
    intro e he
    rcases List.mem_append.mp (step_scope _ he) with old | new
    · exact ih.1 old
    · exact List.mem_append_right _ (pool_mono ih.2.1.subset new)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation
