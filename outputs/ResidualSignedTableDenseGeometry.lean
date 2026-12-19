import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredLocalRelationsDense

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1000000

private theorem forward {f : CNF Nat} {r : Row} (hr : r ∈ dense f) :
    ∃ q ∈ Padding.pad f,r.map Prod.fst = q.map Prod.fst := by
  rcases List.mem_append.mp hr with core | extra
  · exact ⟨r,List.mem_append_left _ core,rfl⟩
  · rcases List.mem_append.mp extra with inHub | inBridge
    · obtain ⟨x,y,z,h,used⟩ := hub_origin inHub
      exact ⟨_,List.mem_append_right _ (List.mem_append_left _ (Padding.hub_row h true)),lock_names used⟩
    · obtain ⟨v,hv,y,z,h,used⟩ := bridge_origin inBridge
      exact ⟨_,List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨v,hv,Padding.bridge_row h true⟩)),link_names used⟩

private theorem backward {f : CNF Nat} {r : Row} (hr : r ∈ Padding.pad f) :
    ∃ q ∈ dense f,r.map Prod.fst = q.map Prod.fst := by
  rcases List.mem_append.mp hr with core | extra
  · exact ⟨r,List.mem_append_left _ core,rfl⟩
  · obtain ⟨x,y,z,_,rfl,hy,hz,yx,zx,zy,origin⟩ := Padding.attachment_row extra
    rcases origin with hx | ⟨v,hv,rfl⟩
    · have tripleListed := Padding.triple_iff.mpr ⟨Padding.pair_iff.mpr ⟨hx,hy,yx⟩,hz,zx,zy⟩
      have first : PolarityChange.row mask (triple x y z false true false) ∈ lock x y z :=
        List.mem_map_of_mem List.mem_cons_self
      exact ⟨_,lock_listed tripleListed first,rfl⟩
    · have first : PolarityChange.row mask (triple (Padding.home v) y z false true false) ∈ link (Padding.home v) y z :=
        List.mem_map_of_mem List.mem_cons_self
      exact ⟨_,link_listed hv (Padding.pair_iff.mpr ⟨hy,hz,zy⟩) first,rfl⟩

private theorem names_mono {f g : CNF Nat}
    (transfer : ∀ r ∈ f,∃ q ∈ g,r.map Prod.fst = q.map Prod.fst) :
    f.distinctVars ⊆ g.distinctVars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  obtain ⟨q,hq,same⟩ := transfer r hr
  have seen : v ∈ q.map Prod.fst := by rw [← same]; exact List.mem_map_of_mem hl
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp seen
  exact DenseObstruction.active hq hl'

theorem names_match {f : CNF Nat} {v : Nat} :
    v ∈ (dense f).distinctVars ↔ v ∈ (Padding.pad f).distinctVars :=
  ⟨fun hv => names_mono (f := dense f) (g := Padding.pad f) (fun _ h => forward h) hv,
    fun hv => names_mono (f := Padding.pad f) (g := dense f) (fun _ h => backward h) hv⟩

theorem dense_robust (f : CNF Nat) (e : TwoTerminal.Ends) :
    ∃ h,Away e h ∧ Spans (dense f) e h ∧ Misses (dense f) e := by
  obtain ⟨h,off,bridge,excluded⟩ := Padding.pad_robust f e
  refine ⟨h,off,?_,?_⟩
  · intro v hv hvOff apart
    obtain ⟨r,hr,l,hl,m,hm,eqL,eqM,away⟩ := bridge v (names_match.mp hv) hvOff apart
    obtain ⟨s,hs,names⟩ := backward hr
    have first : h ∈ s.map Prod.fst := by rw [← names,← eqL]; exact List.mem_map_of_mem hl
    have second : v ∈ s.map Prod.fst := by rw [← names,← eqM]; exact List.mem_map_of_mem hm
    obtain ⟨t,ht,atHub⟩ := List.mem_map.mp first
    obtain ⟨u,hu,atV⟩ := List.mem_map.mp second
    refine ⟨s,hs,t,ht,u,hu,atHub,atV,?_⟩
    intro z hz
    have namesOn : z.1 ∈ r.map Prod.fst := names.symm ▸ (List.mem_map_of_mem hz)
    obtain ⟨z',seen,same⟩ := List.mem_map.mp namesOn
    exact same ▸ away z' seen
  · intro p
    obtain ⟨r,hr,offP,away⟩ := excluded p
    obtain ⟨s,hs,names⟩ := backward hr
    refine ⟨s,hs,by simpa only [← names] using offP,?_⟩
    intro z hz
    have namesOn : z.1 ∈ r.map Prod.fst := names.symm ▸ (List.mem_map_of_mem hz)
    obtain ⟨z',seen,same⟩ := List.mem_map.mp namesOn
    exact same ▸ away z' seen

theorem region_declines {f : CNF Nat} (shape : Ternary f) : select (dense f) = none :=
  select_none (board_shape shape) (dense_robust f)

theorem region_stable {f : CNF Nat} (shape : Ternary f) : Regions.run (dense f) = dense f := by
  have fix : Regions.step (dense f) = dense f := by simp [Regions.step,region_declines shape]
  exact Function.iterate_fixed fix _

private theorem standardized (f : CNF Nat) {x y z : Nat}
    (ht : (x,y,z) ∈ Padding.triples) (diff : mask y = !mask x) (b : Bool) :
    [(x,b),(y,b),(z,b)] ∈ dense f := by
  let source := triple x y z (signedValue b (mask x)) (signedValue b (mask y)) (signedValue b (mask z))
  have src : source ∈
      [triple x y z false true false,triple x y z false true true,
       triple x y z true false false,triple x y z true false true] := by
    cases bx : mask x <;> cases bz : mask z <;> cases b <;>
      simp [source,diff,bx,bz,signedValue]
  have paint : PolarityChange.row mask source = [(x,b),(y,b),(z,b)] := by
    change [(x,signedValue (signedValue b (mask x)) (mask x)),
      (y,signedValue (signedValue b (mask y)) (mask y)),
      (z,signedValue (signedValue b (mask z)) (mask z))] = _
    have undo (m : Bool) : signedValue (signedValue b m) m = b := by cases m <;> cases b <;> rfl
    rw [undo,undo,undo]
  exact paint ▸ lock_listed ht (List.mem_map_of_mem src)

theorem monochromatic (f : CNF Nat) : UniformAutarky.MonochromaticOccurrences (dense f) := by
  intro v used b
  rcases Padding.names_cases (names_match.mp (CNF.mem_distinctVars.mpr used)) with small | ⟨u,hu,rfl⟩
  · let y := if v < 3 then 3 else 0
    let z := if v = 1 then 2 else 1
    have ht : (v,y,z) ∈ Padding.triples := by
      apply Padding.triple_iff.mpr
      refine ⟨Padding.pair_iff.mpr ⟨small,?_,?_⟩,?_,?_,?_⟩ <;>
        dsimp [y,z] <;> split <;> (try split) <;> omega
    have flag : mask y = !mask v := by
      by_cases caseSplit : v < 3 <;> simp [mask,y,caseSplit]
    exact ⟨_,standardized f ht flag b,by simp,by simp⟩
  · cases b
    · have member : PolarityChange.row mask (triple (Padding.home u) 0 3 false true false) ∈
          link (Padding.home u) 0 3 := List.mem_map_of_mem List.mem_cons_self
      have got := link_listed hu (Padding.pair_iff.mpr (by decide : 0 < 6 ∧ 3 < 6 ∧ 3 ≠ 0)) member
      have eq : PolarityChange.row mask (triple (Padding.home u) 0 3 false true false) =
          [(Padding.home u,false),(0,false),(3,false)] := by
        have far : ¬ Padding.home u < 3 := by unfold Padding.home; omega
        simp [PolarityChange.row,PolarityChange.lit,triple,mask,far,signedValue]
      exact ⟨_,eq ▸ got,by simp,by simp⟩
    · have member : PolarityChange.row mask (triple (Padding.home u) 3 0 true true false) ∈
          link (Padding.home u) 3 0 := List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have got := link_listed hu (Padding.pair_iff.mpr (by decide : 3 < 6 ∧ 0 < 6 ∧ 0 ≠ 3)) member
      have eq : PolarityChange.row mask (triple (Padding.home u) 3 0 true true false) =
          [(Padding.home u,true),(3,true),(0,true)] := by
        have far : ¬ Padding.home u < 3 := by unfold Padding.home; omega
        simp [PolarityChange.row,PolarityChange.lit,triple,mask,far,signedValue]
      exact ⟨_,eq ▸ got,by simp,by simp⟩

theorem uniform_stable (f : CNF Nat) (b : Bool) : UniformAutarky.step (dense f) b = dense f :=
  UniformAutarky.fixed_of_monochromatic (monochromatic f) b

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned

