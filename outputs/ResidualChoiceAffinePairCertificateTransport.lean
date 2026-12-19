import ResidualChoiceAffinePairUnitReplay

/-! Replay width-two consequences across the exact saturation transitions. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.UnitReplay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open AffinePhaseClosure (cofactor)
open SignedPropagationSubstitution (signedValue)


def Falsifies (a : Partial) (r : Clause Nat) : Prop :=
  ∀ l ∈ r, a l.1 = some (!l.2)

def Certified (f : CNF Nat) (r : Clause Nat) : Prop :=
  ∀ a : Partial, Open a f → ¬ Falsifies a r

inductive Derivation : CNF Nat → Prop
  | done {f : CNF Nat} : (¬ ∃ a, Open a f) → Derivation f
  | add {f : CNF Nat} (r : Clause Nat) : r.length ≤ 2 → Certified f r →
      Derivation (r :: f) → Derivation f

theorem Derivation.of_trace {f : CNF Nat} (trace : Probe.Trace 0 f) : Derivation f :=
  .done (fun ⟨a,good⟩ => trace_excludes trace a good)

theorem Derivation.mono {f g : CNF Nat} (d : Derivation f)
    (sub : ∀ a, Open a g → Open a f) : Derivation g := by
  induction d generalizing g with
  | done no => exact .done (fun ⟨a,good⟩ => no ⟨a,sub a good⟩)
  | add r short tested _ ih =>
    refine .add r short (fun a good => tested a (sub a good)) (ih ?_)
    intro a good q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact good q List.mem_cons_self
    · exact sub a (fun _ h => good _ (List.mem_cons_of_mem _ h)) q hq

private theorem pin_false {a : Partial} {r : Clause Nat} {l : Lit}
    (miss : l ∉ r) (bad : Falsifies a (r.filter (· ≠ Unate.flip l))) : Falsifies (pin a l) r := by
  intro k used
  by_cases same : k = Unate.flip l
  · subst k
    rcases l with ⟨v,b⟩
    simp [pin,Unate.flip]
  · have stays : k ∈ r.filter (· ≠ Unate.flip l) := List.mem_filter.mpr ⟨used,decide_eq_true same⟩
    simpa [pin,not_fixed_name miss stays] using bad k stays

theorem Derivation.restrict {f : CNF Nat} (d : Derivation f) (l : Lit) :
    Derivation (cofactor f l) := by
  induction d with
  | done no => exact .done (fun ⟨a,good⟩ => no ⟨pin a l,open_pin l good⟩)
  | @add f r short tested _ ih =>
    by_cases miss : l ∈ r
    · simpa [cofactor,CNF.restrict,miss] using ih
    · have eq : cofactor (r :: f) l = r.filter (· ≠ Unate.flip l) :: cofactor f l := by
        simp [cofactor,CNF.restrict,miss,Unate.flip]
        apply List.filter_congr
        intro x _
        by_cases same : x = (l.1,!l.2) <;> simp [same]
      exact .add _ ((List.length_filter_le ..).trans short)
        (fun a good bad => tested (pin a l) (open_pin l good) (pin_false miss bad)) (eq ▸ ih)

private theorem length_of_two {a b : Lit} {r : Clause Nat}
    (ha : a ∈ r) (hb : b ∈ r) (apart : a ≠ b) : 2 ≤ r.length := by
  cases r with
  | nil => simp at ha
  | cons l r =>
    cases r with
    | nil => simp_all
    | cons k r => simp

theorem good_taut {r : Clause Nat} (a : Partial)
    (taut : SignedPropagationSubstitution.tautology r = true) : RowOpen a r := by
  obtain ⟨⟨v,b⟩,used,pair⟩ := List.any_eq_true.mp taut
  have other : (v,!b) ∈ r := List.contains_iff_mem.mp pair
  cases yes : a v with
  | none =>
    exact Or.inr (length_of_two
      (List.mem_filter.mpr ⟨used,by simp [yes]⟩)
      (List.mem_filter.mpr ⟨other,by simp [yes]⟩)
      (by cases b <;> simp))
  | some c =>
    cases b <;> cases c
    · exact Or.inl ⟨(v,false),used,yes⟩
    · exact Or.inl ⟨(v,true),other,yes⟩
    · exact Or.inl ⟨(v,false),other,yes⟩
    · exact Or.inl ⟨(v,true),used,yes⟩

def renamed (s : SignedPropagationSubstitution.Substitution Nat) (a : Partial) : Partial :=
  fun v => (a (s v).1).map (fun b => signedValue b (s v).2)

private theorem sign_at (s : SignedPropagationSubstitution.Substitution Nat) (a : Partial)
    (l : Lit) (truth : Bool) :
    renamed s a l.1 = some (if truth then l.2 else !l.2) ↔
      a (SignedPropagationSubstitution.rename s l).1 = some (if truth then (SignedPropagationSubstitution.rename s l).2 else !(SignedPropagationSubstitution.rename s l).2) := by
  unfold renamed SignedPropagationSubstitution.rename
  dsimp only
  cases a (s l.1).1 <;> cases (s l.1).2 <;> cases l.2 <;> cases truth <;> simp [signedValue]

private theorem open_rename_row (s : SignedPropagationSubstitution.Substitution Nat)
    {a : Partial} {r : Clause Nat} (good : RowOpen a (r.map (SignedPropagationSubstitution.rename s)).dedup) :
    RowOpen (renamed s a) r := by
  rcases good with ⟨l,hl,yes⟩ | count
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
    exact Or.inl ⟨k,hk,(sign_at s a k true).mpr yes⟩
  · apply Or.inr
    have eq : kept a (r.map (SignedPropagationSubstitution.rename s)) = (kept (renamed s a) r).map (SignedPropagationSubstitution.rename s) := by
      simp only [kept,List.filter_map]
      apply congrArg (List.map (SignedPropagationSubstitution.rename s))
      apply List.filter_congr
      intro l _
      change (a (SignedPropagationSubstitution.rename s l).1 != some (!(SignedPropagationSubstitution.rename s l).2)) =
        (renamed s a l.1 != some (!l.2))
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      exact not_congr (sign_at s a l false).symm
    have le : (kept a (r.map (SignedPropagationSubstitution.rename s)).dedup).length ≤ (kept a (r.map (SignedPropagationSubstitution.rename s))).length :=
      ((List.dedup_sublist _).filter _).length_le
    simpa only [eq,List.length_map] using count.trans le

private theorem falsifies_rename (s : SignedPropagationSubstitution.Substitution Nat)
    {a : Partial} {r : Clause Nat} (h : Falsifies a (r.map (SignedPropagationSubstitution.rename s)).dedup) :
    Falsifies (renamed s a) r :=
  fun l used => (sign_at s a l false).mpr
    (h _ (List.mem_dedup.mpr (List.mem_map_of_mem used)))

private def project (s : SignedPropagationSubstitution.Substitution Nat) (f : CNF Nat) : CNF Nat :=
  HornPair.clean (SignedPropagationSubstitution.rewrite s f)

private theorem rewrite_cons (s : SignedPropagationSubstitution.Substitution Nat)
    (r : Clause Nat) (f : CNF Nat) :
    project s (r :: f) =
      if SignedPropagationSubstitution.tautology (r.map (SignedPropagationSubstitution.rename s)) then project s f
      else (r.map (SignedPropagationSubstitution.rename s)).dedup :: project s f := by
  cases h : SignedPropagationSubstitution.tautology (r.map (SignedPropagationSubstitution.rename s)) <;>
    simp [project,HornPair.clean,SignedPropagationSubstitution.rewrite,h]

private theorem open_rewrite (s : SignedPropagationSubstitution.Substitution Nat)
    {a : Partial} {f : CNF Nat} (good : Open a (project s f)) : Open (renamed s a) f := by
  intro r used
  apply open_rename_row s
  cases h : SignedPropagationSubstitution.tautology (r.map (SignedPropagationSubstitution.rename s))
  · apply good
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem used,by simp [h]⟩,rfl⟩
  · apply good_taut
    obtain ⟨l,one,two⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨l,List.mem_dedup.mpr one,
      List.contains_iff_mem.mpr (List.mem_dedup.mpr (List.contains_iff_mem.mp two))⟩

private theorem Derivation.rewrite {f : CNF Nat} (d : Derivation f)
    (s : SignedPropagationSubstitution.Substitution Nat) : Derivation (project s f) := by
  induction d with
  | done no => exact .done (fun ⟨a,good⟩ => no ⟨_,open_rewrite s good⟩)
  | @add f r short tested _ ih =>
    cases taut : SignedPropagationSubstitution.tautology (r.map (SignedPropagationSubstitution.rename s))
    · have rest : Derivation ((r.map (SignedPropagationSubstitution.rename s)).dedup :: project s f) := by
        simpa [rewrite_cons,taut] using ih
      refine .add _ ?_ (fun a good bad => tested _ (open_rewrite s good) (falsifies_rename s bad)) rest
      exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using short)
    · simpa [rewrite_cons,taut] using ih

private theorem Derivation.dedup {f : CNF Nat} (d : Derivation f) : Derivation f.dedup :=
  d.mono (fun _ good _ used => good _ (List.mem_dedup.mpr used))

theorem Derivation.advance {f : CNF Nat} (d : Derivation f) : Derivation (advance f) := by
  unfold AffinePairSaturation.advance
  split
  · exact d
  · split
    · have more : Derivation (appendFresh f) :=
        d.mono (fun _ good _ used => good _ (List.mem_append_left _ used))
      unfold pairRound
      dsimp only
      split
      · exact more
      · split
        · exact (more.rewrite (HornPair.assignmentAt _ (BinaryQuotient.edges _))).dedup
        · exact more
    · exact (d.restrict _).dedup

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.UnitReplay
