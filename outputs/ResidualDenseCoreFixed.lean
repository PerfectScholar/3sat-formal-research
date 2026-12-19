import ResidualDenseCore

/-! The dense construction is fixed for the three-rule scheduler and both uniform scans. -/
namespace CanonicalResidual.DenseCore

open Cslib.Logic.PL DistinctSupports
open SignedAttachments (attach address vars_address address_occurs)
open SignedPropagationSubstitution (signedValue)

private theorem elsewhere {f : CNF Nat} (roots : HasTwoRoots f) (a : Nat) :
    ∃ b ∈ f.distinctVars, a ≠ b := by
  obtain ⟨u,hu,v,hv,apart⟩ := roots
  by_cases eq : a = u
  · exact ⟨v,hv,fun same => apart (eq.symm.trans same)⟩
  · exact ⟨u,hu,eq⟩

theorem positive_partner {f : CNF Nat} (roots : HasTwoRoots f) {u : Nat} (hu : u ∈ (attach f).vars) :
    ∃ v ∈ (attach f).vars, u ≠ v ∧ pairSign u v = true := by
  obtain ⟨a,ha,i,rfl⟩ := vars_address f hu
  obtain ⟨b,hb,apart⟩ := elsewhere roots a
  exact ⟨address b 0,address_occurs hb 0,fun eq => apart (SignedAttachments.address_injective eq).1,
    by simp [pairSign,apart]⟩

theorem negative_partner {f : CNF Nat} {u : Nat} (hu : u ∈ (attach f).vars) :
    ∃ v ∈ (attach f).vars, u ≠ v ∧ pairSign u v = false := by
  obtain ⟨a,ha,i,rfl⟩ := vars_address f hu
  by_cases zero : i = 0
  · subst i
    exact ⟨address a 1,address_occurs ha 1,fun eq => (by decide : (0 : Fin 6) ≠ 1)
      (SignedAttachments.address_injective eq).2,by simp [pairSign,flip]⟩
  · exact ⟨address a 0,address_occurs ha 0,fun eq => zero (SignedAttachments.address_injective eq).2,
      by simp [pairSign,flip]⟩

private theorem monochrome_link {f : CNF Nat} {u v w : Nat} {b : Bool}
    (hu : u ∈ (attach f).vars) (hv : v ∈ (attach f).vars) (apart : u ≠ v)
    (sign : pairSign u v = b) (names : w = 0 ∨ w = shift u ∨ w = shift v) :
    ∃ r ∈ complete f, (w,b) ∈ r ∧ ∀ l ∈ r, l.2 = b := by
  refine ⟨link u v,link_used hu hv apart,mem_link.mpr ⟨sign.symm,names⟩,?_⟩
  rintro ⟨x,s⟩ hl
  exact (mem_link.mp hl).1.trans sign

theorem complete_monochromatic {f : CNF Nat} (roots : HasTwoRoots f) :
    UniformAutarky.MonochromaticOccurrences (complete f) := by
  have partner {u : Nat} (hu : u ∈ (attach f).vars) (b : Bool) :
      ∃ v ∈ (attach f).vars, u ≠ v ∧ pairSign u v = b := by
    cases b
    · exact negative_partner hu
    · exact positive_partner roots hu
  intro w hw b
  rcases variable_cases hw with rfl | ⟨u,hu,rfl⟩
  · obtain ⟨a,ha,_,_,_⟩ := roots
    have live := address_occurs ha 0
    obtain ⟨v,hv,apart,sign⟩ := partner live b
    exact monochrome_link live hv apart sign (Or.inl rfl)
  · obtain ⟨v,hv,apart,sign⟩ := partner hu b
    exact monochrome_link hu hv apart sign (Or.inr (Or.inl rfl))

theorem uniform_fixed {f : CNF Nat} (roots : HasTwoRoots f) (b : Bool) :
    UniformAutarky.step (complete f) b = complete f :=
  UniformAutarky.fixed_of_monochromatic (complete_monochromatic roots) b

theorem complete_pairs {f : CNF Nat} (roots : HasTwoRoots f) :
    ∀ u ∈ (complete f).vars, ∀ v ∈ (complete f).vars, u ≠ v →
      ∃ r ∈ complete f, (∃ l ∈ r, l.1 = u) ∧ (∃ l ∈ r, l.1 = v) := by
  have hub {u : Nat} (hu : u ∈ (attach f).vars) :
      ∃ r ∈ complete f, (∃ l ∈ r, l.1 = 0) ∧ (∃ l ∈ r, l.1 = shift u) := by
    obtain ⟨v,hv,apart,sign⟩ := positive_partner roots hu
    exact ⟨link u v,link_used hu hv apart,
      ⟨(0,true),mem_link.mpr ⟨sign.symm,Or.inl rfl⟩,rfl⟩,
      ⟨(shift u,true),mem_link.mpr ⟨sign.symm,Or.inr (Or.inl rfl)⟩,rfl⟩⟩
  intro u hu v hv apart
  rcases variable_cases hu with rfl | ⟨x,hx,rfl⟩
  · rcases variable_cases hv with rfl | ⟨y,hy,rfl⟩
    · exact (apart rfl).elim
    · exact hub hy
  · rcases variable_cases hv with rfl | ⟨y,hy,rfl⟩
    · obtain ⟨r,hr,a,b⟩ := hub hx
      exact ⟨r,hr,b,a⟩
    · refine ⟨link x y,link_used hx hy (fun eq => apart (congrArg shift eq)),?_,?_⟩
      · exact ⟨(shift x,pairSign x y),mem_link.mpr ⟨rfl,Or.inr (Or.inl rfl)⟩,rfl⟩
      · exact ⟨(shift y,pairSign x y),mem_link.mpr ⟨rfl,Or.inr (Or.inr rfl)⟩,rfl⟩

private def sample (v : Nat) : Clause Nat :=
  (PolarityChange.row flip [(address v 5,true),(address v 0,true),(address v 1,false)]).relabel shift

private theorem sample_used {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) : sample v ∈ complete f := by
  apply core_used
  apply List.mem_map_of_mem
  apply List.mem_map_of_mem
  apply SignedAttachments.attached_row hv
  apply List.mem_map.mpr
  exact ⟨[(5,true),(0,true),(1,false)],by simp [SignedAttachments.template],rfl⟩

private theorem sample_scope {v : Nat} {l : Literal Nat} (hl : l ∈ sample v) :
    ∃ i : Fin 6, l.1 = shift (address v i) := by
  simp only [sample,PolarityChange.row,Clause.relabel,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨5,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem complete_wide {f : CNF Nat} (roots : HasTwoRoots f) (x y : Nat) (different : x ≠ y) :
    ∃ r ∈ complete f, 3 ≤ r.length ∧ ∀ l ∈ r, l.1 ≠ x ∧ l.1 ≠ y := by
  obtain ⟨a,ha,b,hb,apart⟩ := roots
  have avoidHub (other : Nat) :
      ∃ r ∈ complete f, 3 ≤ r.length ∧ ∀ l ∈ r, l.1 ≠ 0 ∧ l.1 ≠ other := by
    by_cases used : ∃ l ∈ sample a, l.1 = other
    · obtain ⟨l,hl,eq⟩ := used
      obtain ⟨i,aName⟩ := sample_scope hl
      refine ⟨sample b,sample_used hb,le_rfl,fun m hm => ?_⟩
      obtain ⟨j,bName⟩ := sample_scope hm
      refine ⟨bName ▸ shift_ne_zero _,fun bad => apart ?_⟩
      exact (SignedAttachments.address_injective (shift_injective
        (aName.symm.trans (eq.trans (bad.symm.trans bName))))).1
    · refine ⟨sample a,sample_used ha,le_rfl,fun l hl => ?_⟩
      obtain ⟨i,eq⟩ := sample_scope hl
      exact ⟨eq ▸ shift_ne_zero _,fun bad => used ⟨l,hl,bad⟩⟩
  by_cases xZero : x = 0
  · subst x
    exact avoidHub y
  by_cases yZero : y = 0
  · subst y
    obtain ⟨r,hr,count,off⟩ := avoidHub x
    exact ⟨r,hr,count,fun l hl => (off l hl).symm⟩
  let all := (Finset.univ : Finset (Fin 6)).image (address a)
  have size : all.card = 6 := by
    unfold all
    rw [Finset.card_image_of_injective _ (fun _ _ eq => (SignedAttachments.address_injective eq).2),
      Finset.card_univ,Fintype.card_fin]
  let rest := (all.erase (x-1)).erase (y-1)
  have left := Finset.pred_card_le_card_erase (s := all) (a := x-1)
  have right := Finset.pred_card_le_card_erase (s := all.erase (x-1)) (a := y-1)
  have enough : 1 < rest.card := by unfold rest; omega
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp enough
  have facts (w : Nat) (hw : w ∈ rest) :
      w ∈ (attach f).vars ∧ shift w ≠ x ∧ shift w ≠ y := by
    obtain ⟨ny,inner⟩ := Finset.mem_erase.mp hw
    obtain ⟨nx,inAll⟩ := Finset.mem_erase.mp inner
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inAll
    exact ⟨address_occurs ha i,fun eq => nx (by unfold shift at eq; omega),
      fun eq => ny (by unfold shift at eq; omega)⟩
  obtain ⟨uActive,ux,uy⟩ := facts u hu
  obtain ⟨vActive,vx,vy⟩ := facts v hv
  refine ⟨link u v,link_used uActive vActive ne,le_rfl,?_⟩
  rintro ⟨w,s⟩ hl
  rcases (mem_link.mp hl).2 with eq | eq | eq
  · exact ⟨eq ▸ Ne.symm xZero,eq ▸ Ne.symm yZero⟩
  · exact ⟨eq ▸ ux,eq ▸ uy⟩
  · exact ⟨eq ▸ vx,eq ▸ vy⟩

private theorem count_distinct {f : CNF Nat} {r s : Clause Nat} {w : Nat} {b : Bool}
    (hr : r ∈ f) (hs : s ∈ f) (apart : r ≠ s) (usedR : (w,b) ∈ r) (usedS : (w,b) ∈ s) :
    2 ≤ (BoundedPivot.signedRows f w b).length := by
  have hR : r ∈ BoundedPivot.signedRows f w b := List.mem_filter.mpr ⟨hr,decide_eq_true usedR⟩
  have hS : s ∈ BoundedPivot.signedRows f w b := List.mem_filter.mpr ⟨hs,decide_eq_true usedS⟩
  by_contra! short
  have stays := List.length_pos_of_mem hR
  obtain ⟨v,one⟩ := List.length_eq_one_iff.mp
    (show (BoundedPivot.signedRows f w b).length = 1 by omega)
  rw [one] at hR hS
  exact apart ((List.mem_singleton.mp hR).trans (List.mem_singleton.mp hS).symm)

private def liftLiteral (l : Literal Nat) : Literal Nat :=
  (shift l.1,signedValue l.2 (flip l.1))

private theorem liftLiteral_injective : Function.Injective liftLiteral := by
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  have same : x = y := shift_injective (congrArg Prod.fst eq)
  subst y
  have eqBit := congrArg (fun l : Literal Nat => l.2) eq
  cases hx : flip x <;> simp_all [liftLiteral,signedValue]

private theorem core_map (f : CNF Nat) : core f = (attach f).map (List.map liftLiteral) := by
  simp [core,PolarityChange.formula,PolarityChange.row,CNF.relabel,Clause.relabel,PolarityChange.lit,
    List.map_map,Function.comp_def,liftLiteral]

private theorem shift_count {f : CNF Nat} {u : Nat} (hu : u ∈ (attach f).vars) (b : Bool) :
    2 ≤ (BoundedPivot.signedRows (complete f) (shift u) b).length := by
  let a := signedValue b (flip u)
  obtain ⟨r,hr,s,hs,ne,rl,sl⟩ := SignedAttachments.two_distinct_signed_rows f hu a
  have lit : liftLiteral (u,a) = (shift u,b) := by
    cases hx : flip u <;> simp [liftLiteral,a,signedValue,hx]
  have place (q : Clause Nat) (hq : q ∈ attach f) : q.map liftLiteral ∈ complete f := by
    apply core_used
    rw [core_map]
    exact List.mem_map_of_mem hq
  exact count_distinct (place r hr) (place s hs) (fun eq => ne ((List.map_inj_right liftLiteral_injective).mp eq))
    (lit ▸ List.mem_map_of_mem rl) (lit ▸ List.mem_map_of_mem sl)

private theorem hub_count {f : CNF Nat} (roots : HasTwoRoots f) (b : Bool) :
    2 ≤ (BoundedPivot.signedRows (complete f) 0 b).length := by
  obtain ⟨v,hv,_,_,_⟩ := roots
  let i : Fin 6 := if b then 1 else 0
  let j : Fin 6 := if b then 2 else 1
  let k : Fin 6 := if b then 3 else 2
  let u := address v i
  let w := address v j
  let z := address v k
  have uw : u < w := by cases b <;> simp [u,w,i,j,address]
  have uz : u < z := by cases b <;> simp [u,z,i,k,address]
  have wz : w ≠ z := by cases b <;> simp [w,z,j,k,address]
  have a : pairSign u w = b := by cases b <;> simp [u,w,i,j,pairSign,flip]
  have c : pairSign u z = b := by cases b <;> simp [u,z,i,k,pairSign,flip]
  have distinct : link u w ≠ link u z := by
    intro eq
    have atEnd := congrArg (fun r : Clause Nat => (r.getD 2 (0,false)).1) eq
    exact wz (shift_injective (by simpa [link,max_eq_right uw.le,max_eq_right uz.le] using atEnd))
  exact count_distinct (link_used (address_occurs hv i) (address_occurs hv j) uw.ne)
    (link_used (address_occurs hv i) (address_occurs hv k) uz.ne) distinct
    (mem_link.mpr ⟨a.symm,Or.inl rfl⟩) (mem_link.mpr ⟨c.symm,Or.inl rfl⟩)

theorem complete_count {f : CNF Nat} (roots : HasTwoRoots f) :
    ∀ v ∈ (complete f).vars, ∀ b, 2 ≤ (BoundedPivot.signedRows (complete f) v b).length := by
  intro w hw b
  rcases variable_cases hw with rfl | ⟨u,hu,rfl⟩
  · exact hub_count roots b
  · exact shift_count hu b

theorem complete_fixed {f : CNF Nat} (shape : DistinctThree f) (roots : HasTwoRoots f) :
    BinaryInterfaceSaturation.fixed (complete f) := by
  have output := complete_distinct shape
  have clean v r hr := SignedAttachments.clause_no_opposite (output.1 r hr).1 (output.1 r hr).2 v
  have earlier := PivotChainClosure.fixed_of_two_each (complete f)
    (NAEChain.Rewrite.pairFree_of_distinct output) clean (complete_count roots)
  exact BinaryInterfaceSaturation.fixed_of_pair_cooccurrence (complete f) earlier
    (complete_pairs roots) (fun x _ y _ apart => complete_wide roots x y apart)

end CanonicalResidual.DenseCore

#print axioms CanonicalResidual.DenseCore.complete_fixed
#print axioms CanonicalResidual.DenseCore.uniform_fixed
#print axioms CanonicalResidual.DenseCore.complete_count
