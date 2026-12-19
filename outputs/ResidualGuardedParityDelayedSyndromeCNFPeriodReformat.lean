import ResidualGuardedParityDelayedSyndromeCNFCopyRank

/-! Exact local rewrites cannot loosen a copy consistency guard further. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open Cslib.Logic.PL Cslib.Complexity
open Periods (linear)

private theorem render_shiftSum (fs : Body) (render : Factor → Factor) (s : Periods.Signatures) (j : Nat) :
    Periods.shiftSum (fs.map render) 0 j s = Periods.shiftSum fs 0 j s := by
  simp only [Periods.shiftSum]
  change (((fs.map render).zipIdx).map ((fun k => s k j) ∘ Prod.snd)).sum =
    (fs.zipIdx.map ((fun k => s k j) ∘ Prod.snd)).sum
  simp only [← List.map_map,List.zipIdx_map_snd,List.length_map]

private theorem render_entry {fs : Body} {p : Factor × Nat} {render : Factor → Factor}
    (hp : p ∈ fs.zipIdx) : (render p.1,p.2) ∈ (fs.map render).zipIdx := by
  rw [List.zipIdx_map]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

private theorem transfer_rendered_saturation (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (render target : Factor → Factor)
    (renderScopes : ∀ g ∈ (encode f).2, (render g).1 = g.1)
    (renderLocal : ∀ g ∈ (encode f).2, ∀ a, Local (render g) a ↔ Local g a)
    (targetScopes : ∀ g ∈ (encode f).2, (target g).1 = g.1)
    (targetBase : (target (baseFactor f)).2 = [[]])
    (a : Assignment) (given : (Periods.saturate (encode f).1 ((encode f).2.map render)).Holds a) :
    (Periods.saturate (encode f).1 ((encode f).2.map target)).Holds a := by
  let pack := encode f
  obtain ⟨s,d,shifted,moves⟩ := (Periods.saturate_models ..).mp given
  have baseIn : baseFactor f ∈ pack.2 := List.mem_cons_self
  have baseSlot : (baseFactor f,0) ∈ pack.2.zipIdx := List.mem_cons_self
  have moved := localShift_moves (moves _ (render_entry (render := render) baseSlot))
  have zeroLocal : Local (baseFactor f) (fun _ => 0) := ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
  obtain ⟨b,_,values⟩ := moved _ ((renderLocal _ baseIn _).mpr zeroLocal)
  have atBase (q : Eqn × Nat) (hq : q ∈ pack.1.zipIdx) : value (baseFactor f).1 q.1 b = s 0 q.2 := by
    have eq := values q hq
    change value (render (baseFactor f)).1 q.1 b =
      value (render (baseFactor f)).1 q.1 (fun _ => 0) + s 0 q.2 at eq
    simpa [renderScopes _ baseIn,value] using eq
  have zeros (p : Factor × Nat) (hp : p ∈ (f.zipIdx.map clauseFactor).zipIdx 1)
      (q : Eqn × Nat) (hq : q ∈ pack.1.zipIdx) : s p.2 q.2 = 0 := by
    obtain ⟨g,i⟩ := p
    obtain ⟨cl,hcl,equal⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hp)
    change clauseFactor cl = g at equal
    subst g
    have used : clauseFactor cl ∈ pack.2 := List.mem_cons_of_mem _ (List.mem_map_of_mem hcl)
    have fixed := rigid_congr (renderScopes _ used).symm (fun a => (renderLocal _ used a).symm)
      (encoded_clause_rigid shape hcl)
    have present : (clauseFactor cl,i) ∈ pack.2.zipIdx := List.mem_cons_of_mem _ hp
    exact fixed (s i) (localShift_moves (moves _ (render_entry (render := render) present))) q hq
  apply (Periods.saturate_models ..).mpr
  let d' : Periods.Shifts := fun i _ => if i=0 then b else fun _ => 0
  refine ⟨s,d',?_,?_⟩
  · simpa only [Periods.shiftedGuard,render_shiftSum] using shifted
  · intro p hp
    rw [List.zipIdx_map] at hp
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hp
    have memBody := List.fst_mem_of_mem_zipIdx listed
    rcases List.mem_cons.mp listed with rfl | tail
    · intro option picked
      change option ∈ (target (baseFactor f)).2.zipIdx at picked
      rw [targetBase] at picked
      obtain rfl := List.mem_singleton.mp picked
      refine ⟨by simp [Periods.homogeneous],fun q hq => ?_⟩
      change value (target (baseFactor f)).1 q.1 (d' 0 0) = s 0 q.2
      simpa only [targetScopes _ baseIn,d',ite_true] using atBase q hq
    · have outside : old.2 ≠ 0 := by
        have after := List.le_snd_of_mem_zipIdx tail
        omega
      intro option _
      refine ⟨by simp [Periods.homogeneous,linear,d',outside],fun q hq => ?_⟩
      change value (target old.1).1 q.1 (d' old.2 option.2) = s old.2 q.2
      simp [d',outside,value,zeros old tail q hq]

theorem rendered_saturate_recovers (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (render : Factor → Factor)
    (scopes : ∀ g ∈ (encode f).2, (render g).1 = g.1)
    (models : ∀ g ∈ (encode f).2, ∀ a, Local (render g) a ↔ Local g a)
    (a : Assignment) (holds : (Periods.saturate (encode f).1 ((encode f).2.map render)).Holds a) :
    CopyConsistent f a := by
  have raw := transfer_rendered_saturation f shape render id scopes models (fun _ _ => rfl) rfl a holds
  apply (encoded_saturate_copyConsistent f shape a).mp
  simpa only [List.map_id] using raw

theorem rendered_saturate_exact (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (render : Factor → Factor)
    (scopes : ∀ g ∈ (encode f).2, (render g).1 = g.1)
    (models : ∀ g ∈ (encode f).2, ∀ a, Local (render g) a ↔ Local g a)
    (base : (render (baseFactor f)).2 = [[]]) (a : Assignment) :
    (Periods.saturate (encode f).1 ((encode f).2.map render)).Holds a ↔ CopyConsistent f a := by
  refine ⟨rendered_saturate_recovers f shape render scopes models a,?_⟩
  intro model
  have raw := (encoded_saturate_copyConsistent f shape a).mpr model
  exact transfer_rendered_saturation f shape id render (fun _ _ => rfl) (fun _ _ _ => Iff.rfl)
    scopes base a (by simpa only [List.map_id] using raw)

theorem encoded_checkRows_copy_rank (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (nonempty : 0 < f.length) :
    (checkRows (encode f).1 (encode f).2).length = (copyRows f).length ∧
      ∀ a, (checkRows (encode f).1 (encode f).2).Holds a ↔ CopyConsistent f a := by
  let pack := encode f
  let simple := Parallels.simplify pack.2
  let projected := Periods.saturate pack.1 simple
  let basis := GuardBasis.compact projected
  have semantics (a : Assignment) : projected.Holds a ↔ CopyConsistent f a := by
    apply rendered_saturate_exact f shape Parallels.shorten (fun _ _ => rfl)
      (fun _ _ _ => Parallels.shorten_exact ..)
    change (Parallels.shorten (([],[[]]) : Factor)).2 = [[]]
    decide
  have rawZero : pack.1.Holds (fun _ => 0) := by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := encoded_link f he
    exact (link_exact ..).mpr rfl
  have projectedZero : projected.Holds (fun _ => 0) := (semantics _).mpr ⟨fun _ => 0,fun _ _ _ _ => rfl⟩
  have basisModels (a : Assignment) : basis.Holds a ↔ CopyConsistent f a :=
    (GuardBasis.compact_exact ..).trans (semantics a)
  have equivalent (a : Assignment) : basis.Holds a ↔ (copyRows f).Holds a :=
    (basisModels a).trans (copyRows_exact f a).symm
  have length : basis.length = (copyRows f).length :=
    Nat.le_antisymm (GuardBasis.compact_rowMinimal projected projectedZero _ (fun a => (equivalent a).symm))
      (copyRows_minimal f _ equivalent)
  have fewer : basis.length < (GuardBasis.compact pack.1).length := by
    have rawPositive : 0 < pack.1.length := by
      rw [(ternary_encode_counts f (fun c hc => (shape c hc).1)).1]
      omega
    have occPositive : 0 < (occurrences f).card := by rw [occurrences_count f shape]; exact rawPositive
    obtain ⟨q,hq⟩ := Finset.card_pos.mp occPositive
    have sourcePositive : 0 < (sourceNames f).card := Finset.card_pos.mpr
      ⟨q.2,Finset.mem_image_of_mem Prod.snd hq⟩
    rw [length,copyRows_length,compact_encode_length f shape,← occurrences_count f shape]
    omega
  have prior : checkRowsWithinAlternatives pack.1 simple = basis := by
    rw [checkRowsWithinAlternatives]
    exact ite_eq_left fewer
  let next := checkRowsWithinAlternatives pack.1 (Quotient.improveBody simple)
  let render := Quotient.improve ∘ Parallels.shorten
  have reformatted : Quotient.improveBody simple = pack.2.map render := by
    simp only [Quotient.improveBody,simple,Parallels.simplify,List.map_map,render]
  have scopes (g : Factor) (_ : g ∈ pack.2) : (render g).1 = g.1 :=
    Quotient.improve_names (Parallels.shorten g)
  have models (g : Factor) (hg : g ∈ pack.2) (a : Assignment) : Local (render g) a ↔ Local g a :=
    (Quotient.improve_exact _ a (Parallels.shorten_scoped g ((encode_valid f).1 g hg))).trans
      (Parallels.shorten_exact g a)
  have nextRecovers (a : Assignment) (okay : next.Holds a) : CopyConsistent f a := by
    unfold next checkRowsWithinAlternatives at okay
    dsimp only at okay
    split at okay
    · have raw := (GuardBasis.compact_exact ..).mp okay
      rw [reformatted] at raw
      exact rendered_saturate_recovers f shape render scopes models a raw
    · exact copyConsistent_of_guard ((GuardBasis.compact_exact ..).mp okay)
  have nextZero : next.Holds (fun _ => 0) := by
    unfold next checkRowsWithinAlternatives
    dsimp only
    split
    · exact (GuardBasis.compact_exact ..).mpr
        (Periods.saturate_relaxes pack.1 (Quotient.improveBody simple) _ rawZero)
    · exact (GuardBasis.compact_exact ..).mpr rawZero
  have referenceZero : (copyRows f).Holds (fun _ => 0) :=
    (copyRows_exact ..).mpr ⟨fun _ => 0,fun _ _ _ _ => rfl⟩
  have noShorter : ¬ next.length < basis.length := by
    rw [length]
    exact Nat.not_lt_of_ge (GuardBasis.minimal_rows_ge_of_linear_pullback (copyRows_minimal f)
      referenceZero nextZero id (fun _ _ => rfl)
      (fun a okay => (copyRows_exact ..).mpr (nextRecovers a okay)))
  have selected : checkRows pack.1 pack.2 = basis := by
    unfold checkRows
    dsimp only
    rw [prior]
    split
    · rfl
    · rfl
  rw [selected]
  exact ⟨length,basisModels⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.rendered_saturate_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encoded_checkRows_copy_rank
