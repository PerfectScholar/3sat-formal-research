import ResidualConditionalPartitionRecoverySnapshot

/-! Use the same set of surviving variable names in both phases, with a
different representative map in each phase. A transversal in both
partitions gives a free, bijective coordinate projection. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL
open SignedPropagationSubstitution (Substitution signedValue)

abbrev Keys := List Nat

def Covers (s : Switch) (ks : Keys) : Prop :=
  ∀ (b : Bool) u,u ∈ names s → ∃ w ∈ ks, tagAt s b w = tagAt s b u

def Separates (s : Switch) (ks : Keys) : Prop :=
  ∀ (b : Bool) u v,u ∈ ks → v ∈ ks → tagAt s b u = tagAt s b v → u = v

def Valid (s : Switch) (ks : Keys) : Prop := ks ⊆ names s ∧ Covers s ks ∧ Separates s ks

def coverage (s : Switch) (ks : Keys) (b : Bool) (u : Nat) : Bool :=
  ks.any fun v => tagAt s b v == tagAt s b u

def separated (s : Switch) (ks : Keys) (b : Bool) (u : Nat) : Bool :=
  ks.all fun v => (u == v) || (tagAt s b v != tagAt s b u)

def check (s : Switch) (ks : Keys) : Bool :=
  ks.all (fun v => (names s).contains v) &&
    ((names s).all fun u => coverage s ks false u && coverage s ks true u) &&
    (ks.all fun u => separated s ks false u && separated s ks true u)

theorem check_exact (s : Switch) (ks : Keys) : check s ks = true ↔ Valid s ks := by
  have covers (b : Bool) (u : Nat) :
      coverage s ks b u = true ↔ ∃ w ∈ ks,tagAt s b w = tagAt s b u := by
    simp [coverage,List.any_eq_true]
  have sep (b : Bool) (u : Nat) :
      separated s ks b u = true ↔ ∀ v ∈ ks,tagAt s b u = tagAt s b v → u = v := by
    unfold separated
    rw [List.all_eq_true]
    apply forall_congr'
    intro v
    apply imp_congr_right
    intro _
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    rw [ne_comm,or_comm,imp_iff_not_or]
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,covers,sep]
  constructor
  · intro h
    exact ⟨h.1.1,fun b u hu => by cases b; exact (h.1.2 u hu).1; exact (h.1.2 u hu).2,
      fun b u v hu hv => by cases b; exact (h.2 u hu).1 v hv; exact (h.2 u hu).2 v hv⟩
  · intro h
    exact ⟨⟨h.1,fun u hu => ⟨h.2.1 false u hu,h.2.1 true u hu⟩⟩,
      fun u hu => ⟨fun v hv => h.2.2 false u v hu hv,fun v hv => h.2.2 true u v hu hv⟩⟩

def locate (s : Switch) (ks : Keys) (b : Bool) (u : Nat) : Option Nat :=
  ks.find? fun v => tagAt s b v == tagAt s b u

def chosen (s : Switch) (ks : Keys) (b : Bool) (u : Nat) : Nat :=
  if u == s.1 then u else (locate s ks b u).getD u

def substAt (s : Switch) (ks : Keys) (b : Bool) : Substitution Nat :=
  fun u => (chosen s ks b u,base (atPhase s b) u ^^ base (atPhase s b) (chosen s ks b u))

private theorem unguarded {s : Switch} {u : Nat} (used : u ∈ names s) : u ≠ s.1 := by
  simpa using (List.mem_filter.mp used).2

private theorem locate_some {s : Switch} {ks : Keys} {b : Bool} {u w : Nat}
    (hit : locate s ks b u = some w) : w ∈ ks ∧ tagAt s b w = tagAt s b u := by
  exact ⟨List.mem_of_find?_eq_some hit,
    beq_iff_eq.mp (List.find?_some (p := fun v : Nat => tagAt s b v == tagAt s b u) hit)⟩

theorem chosen_ties (s : Switch) (ks : Keys) (b : Bool) (u : Nat) :
    tagAt s b (chosen s ks b u) = tagAt s b u := by
  unfold chosen
  split
  · rfl
  · cases h : locate s ks b u
    · rfl
    · exact (locate_some h).2

theorem chosen_guard (s : Switch) (ks : Keys) (b : Bool) :
    chosen s ks b s.1 = s.1 := by simp [chosen]

theorem chosen_image {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool) {u : Nat}
    (used : u ∈ names s) : chosen s ks b u ∈ ks := by
  rw [chosen,ite_eq_right (by simp [unguarded used])]
  cases h : locate s ks b u with
  | some w => exact (locate_some h).1
  | none =>
    obtain ⟨w,inKeys,tie⟩ := ok.2.1 b u used
    exact ((List.find?_eq_none.mp h) w inKeys (beq_iff_eq.mpr tie)).elim

theorem chosen_outside {s : Switch} {ks : Keys} (keep : ks ⊆ names s) (b : Bool) {u : Nat}
    (outside : u ∉ names s) : chosen s ks b u = u := by
  unfold chosen
  split
  · rfl
  · rename_i ng
    cases h : locate s ks b u with
    | none => rfl
    | some w =>
      have wu := locate_some h
      by_cases eq : u = w
      · exact eq.symm
      · exact (outside (tied_different_are_listed (by simpa using ng)
          (unguarded (keep wu.1)) eq wu.2.symm).1).elim

theorem chosen_keeps {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool) {u : Nat}
    (used : u ∈ ks) : chosen s ks b u = u :=
  ok.2.2 b _ _ (chosen_image ok b (ok.1 used)) used (chosen_ties s ks b u)

private theorem same_representative {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool)
    {u v : Nat} (ul : u ∈ names s) (vl : v ∈ names s) (tie : tagAt s b u = tagAt s b v) :
    chosen s ks b u = chosen s ks b v :=
  ok.2.2 b _ _ (chosen_image ok b ul) (chosen_image ok b vl)
    ((chosen_ties s ks b u).trans (tie.trans (chosen_ties s ks b v).symm))

private theorem restored_self {s : Switch} {ks : Keys} {b : Bool} {v : Nat}
    (own : chosen s ks b v = v) (a : Assignment) : SignedPropagationSubstitution.restore (substAt s ks b) a v = a v := by
  unfold SignedPropagationSubstitution.restore substAt
  rw [own]
  cases base (atPhase s b) v <;> rfl

theorem restore_open {s : Switch} {ks : Keys} (keep : ks ⊆ names s) (b : Bool) (a : Assignment)
    {v : Nat} (off : v ∉ names s) : SignedPropagationSubstitution.restore (substAt s ks b) a v = a v :=
  restored_self (chosen_outside keep b off) a

theorem restore_keys {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool) (a : Assignment)
    {v : Nat} (used : v ∈ ks) : SignedPropagationSubstitution.restore (substAt s ks b) a v = a v :=
  restored_self (chosen_keeps ok b used) a

theorem restore_guard (s : Switch) (ks : Keys) (b : Bool) (a : Assignment) :
    SignedPropagationSubstitution.restore (substAt s ks b) a s.1 = a s.1 := restored_self (chosen_guard s ks b) a

private theorem xor_to_readout (x y d e : Bool) :
    ((x ^^ y) = (d ^^ e)) → x = signedValue y (d ^^ e) := by
  cases x <;> cases y <;> cases d <;> cases e <;> decide

theorem restore_is_identity {s : Switch} {b : Bool} {a : Assignment}
    (on : InPhase s b a) {ks : Keys} (keep : ks ⊆ names s) :
    SignedPropagationSubstitution.restore (substAt s ks b) a = a := by
  funext u
  by_cases same : chosen s ks b u = u
  · exact restored_self same a
  · have ug : u ≠ s.1 := fun eq => same (by rw [eq,chosen_guard])
    have vg : chosen s ks b u ≠ s.1 := by
      unfold chosen
      rw [ite_eq_right (by simp [ug])]
      cases h : locate s ks b u
      · exact ug
      · exact unguarded (keep (locate_some h).1)
    exact (xor_to_readout _ _ _ _ (((phase_exact ..).mp on).2 u _ ug vg (chosen_ties s ks b u).symm)).symm

private theorem xor_cancel_rep (x d e k : Bool) :
    ((signedValue x (d ^^ k) ^^ signedValue x (e ^^ k))) = (d ^^ e) := by
  cases x <;> cases d <;> cases e <;> cases k <;> decide

theorem lift_phase {s : Switch} {ks : Keys} (ok : Valid s ks) (b : Bool) {a : Assignment}
    (pin : a s.1 = b) : InPhase s b (SignedPropagationSubstitution.restore (substAt s ks b) a) := by
  apply (phase_exact ..).mpr
  refine ⟨(restore_guard s ks b a).trans pin,fun u v ug vg tie => ?_⟩
  by_cases eq : u = v
  · subst v
    cases SignedPropagationSubstitution.restore (substAt s ks b) a u <;> cases base (atPhase s b) u <;> decide
  · obtain ⟨ul,vl⟩ := tied_different_are_listed ug vg eq tie
    have rep := same_representative ok b ul vl tie
    unfold SignedPropagationSubstitution.restore substAt
    rw [← rep]
    exact xor_cancel_rep ..

end CanonicalResidual.ConditionalPartitionParity.Transversal
