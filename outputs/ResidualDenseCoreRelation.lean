import ResidualDenseCore

/-! Track the exact old solution relation and the support cost of removing the hub. -/
namespace CanonicalResidual.DenseCore

open Cslib.Logic.PL
open SignedAttachments (attach address address_occurs sourceName)
open SignedPropagationSubstitution (signedValue)

def originalName (v : Nat) : Nat := shift (sourceName v)

def extend (a : Nat → Bool) (w : Nat) : Bool :=
  if w = 0 then true else PolarityChange.assignment flip (SignedAttachments.lift a) (w-1)

private theorem extend_shift (a : Nat → Bool) (u : Nat) :
    extend a (shift u) = PolarityChange.assignment flip (SignedAttachments.lift a) u := by
  simp [extend,shift]

private theorem extend_on_original (a : Nat → Bool) (v : Nat) :
    extend a (originalName v) = a v := by
  rw [originalName,extend_shift]
  simp [PolarityChange.assignment,flip,signedValue,SignedAttachments.lift_source]

private theorem flipped_false (a : Nat → Bool) {u : Nat} (mark : u%6 = 0) : extend a (shift u) = false := by
  rw [extend_shift]
  simp [PolarityChange.assignment,flip,SignedAttachments.lift,signedValue,mark]

private theorem negative_witness {u v : Nat} (sign : pairSign u v = false) :
    u%6 = 0 ∨ v%6 = 0 := by
  by_cases left : u%6 = 0
  · exact Or.inl left
  by_cases right : v%6 = 0
  · exact Or.inr right
  simp [pairSign,flip,left,right] at sign

private theorem link_extend (a : Nat → Bool) (u v : Nat) : (link u v).eval (extend a) = true := by
  cases sign : pairSign u v with
  | true =>
    apply (Clause.eval_eq_true_iff ..).mpr
    exact ⟨(0,true),mem_link.mpr ⟨sign.symm,Or.inl rfl⟩,rfl⟩
  | false =>
    rcases negative_witness sign with left | right
    · apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨(shift u,false),mem_link.mpr ⟨sign.symm,Or.inr (Or.inl rfl)⟩,flipped_false a left⟩
    · apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨(shift v,false),mem_link.mpr ⟨sign.symm,Or.inr (Or.inr rfl)⟩,flipped_false a right⟩

theorem complete_exact (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool, (∀ v, b (originalName v) = a v) ∧
      (complete f).eval b = true := by
  constructor
  · intro model
    have original : (core f).eval (extend a) = true := by
      rw [core,CNF.eval_relabel,show extend a ∘ shift =
        PolarityChange.assignment flip (SignedAttachments.lift a) from funext (extend_shift a),
        PolarityChange.formula_eval,PolarityChange.assignment_inverse]
      exact SignedAttachments.lift_eval model
    refine ⟨extend a,extend_on_original a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases row_cases hr with old | ⟨u,_,v,_,_,rfl⟩
    · exact (CNF.eval_eq_true_iff ..).mp original r old
    · exact link_extend a u v
  · rintro ⟨b,agrees,model⟩
    let aOld := PolarityChange.assignment flip (b ∘ shift)
    have sub : (core f).eval b = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (core_used hr))
    rw [core,CNF.eval_relabel,PolarityChange.formula_eval] at sub
    refine (SignedAttachments.attach_exact f a).mpr ⟨aOld,fun v => ?_,sub⟩
    simpa [aOld,PolarityChange.assignment,flip,signedValue,originalName] using agrees v

theorem complete_sat (f : CNF Nat) : (complete f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ originalName,(complete_exact f _).mpr ⟨b,fun _ => rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,holds⟩ := (complete_exact f a).mp model
    exact ⟨b,holds⟩

private theorem row_for_hub {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) (b : Bool) :
    ∃ i j : Fin 6, link (address v i) (address v j) ∈ complete f ∧
      pairSign (address v i) (address v j) = !b := by
  cases b
  · have ne : address v 1 ≠ address v 2 := fun eq => (by decide : (1 : Fin 6) ≠ 2)
      (SignedAttachments.address_injective eq).2
    exact ⟨1,2,link_used (address_occurs hv 1) (address_occurs hv 2) ne,by simp [pairSign,flip]⟩
  · have ne : address v 0 ≠ address v 1 := fun eq => (by decide : (0 : Fin 6) ≠ 1)
      (SignedAttachments.address_injective eq).2
    exact ⟨0,1,link_used (address_occurs hv 0) (address_occurs hv 1) ne,by simp [pairSign,flip]⟩

theorem hub_autarky_support {f : CNF Nat} {assigned : Finset Nat} {a : Nat → Bool}
    (safe : AutarkyWidth.Autarky (complete f) assigned a) (hub : 0 ∈ assigned) :
    f.distinctVars.length + 1 ≤ assigned.card := by
  let roots := (assigned.erase 0).image (fun w => (w-1)/6)
  have includes : f.distinctVars.toFinset ⊆ roots := by
    intro v present
    have hv := List.mem_toFinset.mp present
    obtain ⟨i,j,hr,sign⟩ := row_for_hub hv (a 0)
    obtain ⟨⟨w,b⟩,hl,selected,value⟩ := safe _ hr
      ⟨(0,!a 0),mem_link.mpr ⟨sign.symm,Or.inl rfl⟩,hub⟩
    obtain ⟨bit,side⟩ := mem_link.mp hl
    have mark (t : Fin 6) (eq : w = shift (address v t)) : v ∈ roots := by
      apply Finset.mem_image.mpr
      refine ⟨w,Finset.mem_erase.mpr ⟨eq ▸ shift_ne_zero _,selected⟩,?_⟩
      simp [eq,shift]
    rcases side with rfl | left | right
    · have impossible : a 0 = !a 0 := value.trans (bit.trans sign)
      have no : ∀ b : Bool, b ≠ !b := by decide
      exact (no _ impossible).elim
    · exact mark i left
    · exact mark j right
  have estimate := (Finset.card_le_card includes).trans
    (Finset.card_image_le (s := assigned.erase 0) (f := fun w => (w-1)/6))
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars f)] at estimate
  have size := Finset.card_erase_add_one hub
  omega

end CanonicalResidual.DenseCore

#print axioms CanonicalResidual.DenseCore.complete_exact
#print axioms CanonicalResidual.DenseCore.hub_autarky_support
