import ResidualSignedChoiceHallPairedDemand

/-! Covering a saturated set of designated rows can itself certify the allocation. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

variable {I K : Type*} [Fintype I] [DecidableEq K]

theorem cover_allocates {opts : I → Bool → Finset K} {sign : I → Bool} {anchors : Finset K}
    (size : anchors.card = Fintype.card I) (one : ∀ i,(opts i (sign i) ∩ anchors).card = 1)
    (covered : Covers anchors (fun i => opts i (sign i))) :
    ∃ pick : I → K, Function.Injective pick ∧ ∀ i, opts i (sign i) ∩ anchors = {pick i} := by
  have atSlot (i : I) : ∃ k, opts i (sign i) ∩ anchors = {k} := Finset.card_eq_one.mp (one i)
  choose pick identifies using atSlot
  have exactImage : Finset.univ.image pick = anchors := by
    ext k
    constructor
    · intro chosen
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp chosen
      exact (Finset.mem_inter.mp ((identifies i).symm ▸ Finset.mem_singleton_self _)).2
    · intro need
      obtain ⟨i,hit⟩ := covered k need
      have both := Finset.mem_inter.mpr ⟨hit,need⟩
      rw [identifies i] at both
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Finset.mem_singleton.mp both).symm⟩
  have noDoubles := Finset.injOn_of_card_image_eq (f := pick) (show (Finset.univ.image pick).card = Finset.univ.card by
    rw [exactImage,size,Finset.card_univ])
  exact ⟨pick,fun i j eq => noDoubles (Finset.mem_univ i) (Finset.mem_univ j) eq,identifies⟩

theorem feasibility_iff_cover {required anchors : Finset K} {opts : I → Bool → Finset K}
    (contained : anchors ⊆ required) (size : anchors.card = Fintype.card I)
    (one : ∀ i b,(opts i b ∩ anchors).card = 1) :
    Feasible required opts ↔ ∃ sign : I → Bool, Covers required (fun i => opts i (sign i)) := by
  constructor
  · rintro ⟨sign,_,_,_,cover⟩
    exact ⟨sign,cover⟩
  · rintro ⟨sign,covered⟩
    obtain ⟨pick,inj,assign⟩ := cover_allocates size (fun i => one i _) (fun k needed => covered k (contained needed))
    exact ⟨sign,pick,inj,fun i => (Finset.mem_inter.mp ((assign i).symm ▸ Finset.mem_singleton_self _)).1,covered⟩

theorem anchor_at_most_one {anchors : Finset K} {opts : I → Bool → Finset K} {sign : I → Bool} {k : K}
    (size : anchors.card = Fintype.card I) (one : ∀ i,(opts i (sign i) ∩ anchors).card = 1)
    (covered : Covers anchors (fun i => opts i (sign i))) (anchor : k ∈ anchors)
    {x y : I × Bool} (xOffered : k ∈ opts x.1 x.2) (yOffered : k ∈ opts y.1 y.2)
    (xOn : sign x.1 = x.2) (yOn : sign y.1 = y.2) : x = y := by
  obtain ⟨pick,inj,hits⟩ := cover_allocates size one covered
  have atX : k ∈ opts x.1 (sign x.1) ∩ anchors := Finset.mem_inter.mpr ⟨xOn.symm ▸ xOffered,anchor⟩
  have atY : k ∈ opts y.1 (sign y.1) ∩ anchors := Finset.mem_inter.mpr ⟨yOn.symm ▸ yOffered,anchor⟩
  rw [hits x.1] at atX
  rw [hits y.1] at atY
  have same := inj ((Finset.mem_singleton.mp atX).symm.trans (Finset.mem_singleton.mp atY))
  exact Prod.ext same (xOn.symm.trans ((congrArg sign same).trans yOn))

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
