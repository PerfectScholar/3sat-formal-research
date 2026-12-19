import ResidualScopeMomentBall
import Mathlib.Data.Finset.Option

/-! Degree-bounded Boolean certificates across the two cofactors of a pivot. -/
namespace CanonicalResidual.PinSummary.MomentCofactor

open scoped BigOperators

abbrev Polynomial (I : Type) := Finset I → Field

def eval {I : Type} (p : Polynomial I) (s : Finset I) : Field :=
  ∑ t ∈ s.powerset, p t

def DegreeLE {I : Type} (d : Nat) (p : Polynomial I) : Prop :=
  ∀ s, d < s.card → p s = 0

def Vanishes {I : Type} (bad : Set (Finset I)) (p : Polynomial I) : Prop :=
  ∀ s ∈ bad, eval p s = 0

def HasCertificate {I : Type} (d : Nat) (bad : Set (Finset I)) : Prop :=
  ∃ p : Polynomial I, DegreeLE d p ∧ Vanishes bad p ∧ ∃ s, eval p s ≠ 0

def Minimum {I : Type} (d : Nat) (bad : Set (Finset I)) : Prop :=
  HasCertificate d bad ∧ ∀ e < d, ¬ HasCertificate e bad

variable {I : Type}

abbrev withBit (b : Bool) (s : Finset I) : Finset (Option I) :=
  if b then s.insertNone else s.map Function.Embedding.some

def side (bad : Set (Finset (Option I))) (b : Bool) : Set (Finset I) :=
  {s | withBit b s ∈ bad}

@[simp] theorem eraseNone_withBit (b : Bool) (s : Finset I) :
    (withBit b s).eraseNone = s := by
  cases b <;> simp [withBit]

theorem withBit_decompose [DecidableEq I] (s : Finset (Option I)) :
    withBit (decide (none ∈ s)) s.eraseNone = s := by
  by_cases h : none ∈ s
  · simp [withBit,h,Finset.insert_eq_of_mem h]
  · simp [withBit,h]

def cofactor (p : Polynomial (Option I)) (b : Bool) : Polynomial I :=
  fun s => if b then p (withBit false s) + p (withBit true s) else p (withBit false s)

theorem eval_cofactor (p : Polynomial (Option I)) (b : Bool) (s : Finset I) :
    eval (cofactor p b) s = eval p (withBit b s) := by
  classical
  have mapPowerset :
      (s.map Function.Embedding.some).powerset = s.powerset.map
        ⟨fun t => t.map Function.Embedding.some,Finset.map_injective _⟩ := by
    rw [Finset.map_eq_image,Finset.powerset_image,Finset.map_eq_image]
    congr 1
    ext t
    simp [Finset.map_eq_image]
  have zeroEval :
      (∑ t ∈ (s.map Function.Embedding.some).powerset, p t) =
      ∑ t ∈ s.powerset, p (t.map Function.Embedding.some) := by
    rw [mapPowerset,Finset.sum_map]
    rfl
  cases b
  · exact zeroEval.symm
  · have apart : Disjoint (s.map Function.Embedding.some).powerset
        ((s.map Function.Embedding.some).powerset.image (insert none)) := by
      apply Finset.disjoint_left.mpr
      intro t left right
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp right
      have member := Finset.mem_powerset.mp left (Finset.mem_insert_self none u)
      simp at member
    have lifted : Set.InjOn (insert (none : Option I))
        (↑((s.map Function.Embedding.some).powerset) : Set (Finset (Option I))) := by
      intro u hu v hv eq
      have un : none ∉ u := fun h => by simpa using Finset.mem_powerset.mp hu h
      have vn : none ∉ v := fun h => by simpa using Finset.mem_powerset.mp hv h
      simpa [Finset.erase_insert un,Finset.erase_insert vn] using
        congrArg (fun w : Finset (Option I) => w.erase none) eq
    have insert_eq (t : Finset I) : t.insertNone = insert none (t.map Function.Embedding.some) := by
      ext (i | i) <;> simp
    simp only [eval,cofactor,withBit,Bool.false_eq_true,ite_false,ite_true,insert_eq]
    rw [Finset.sum_add_distrib,Finset.powerset_insert,Finset.sum_union apart,
      Finset.sum_image lifted,zeroEval,mapPowerset,Finset.sum_map]
    rfl

def LeadingMatch (d : Nat) (p q : Polynomial I) : Prop :=
  ∀ s, d ≤ s.card → p s = q s

theorem cofactor_degree {p : Polynomial (Option I)} {d : Nat} (small : DegreeLE d p)
    (b : Bool) : DegreeLE d (cofactor p b) := by
  intro s high
  have no : p (withBit false s) = 0 := small _ (by simpa [withBit] using high)
  have yes : p (withBit true s) = 0 := small _ (by
    change d < (s.insertNone).card
    rw [Finset.card_insertNone]
    omega)
  cases b <;> simp [cofactor,no,yes]

theorem cofactor_match {p : Polynomial (Option I)} {d : Nat} (small : DegreeLE d p) :
    LeadingMatch d (cofactor p false) (cofactor p true) := by
  intro s high
  have yes : p (withBit true s) = 0 := small _ (by
    change d < (s.insertNone).card
    rw [Finset.card_insertNone]
    omega)
  simp [cofactor,yes]

def glue [DecidableEq I] (p q : Polynomial I) : Polynomial (Option I) :=
  fun t => if none ∈ t then q t.eraseNone - p t.eraseNone else p t.eraseNone

theorem glue_cofactor [DecidableEq I] (p q : Polynomial I) :
    cofactor (glue p q) false = p ∧ cofactor (glue p q) true = q := by
  constructor <;> funext s
  · simp [cofactor,glue,withBit]
  · simp [cofactor,glue,withBit]

theorem glue_degree [DecidableEq I] {p q : Polynomial I} {d : Nat} (lp : DegreeLE d p)
    (match_ : LeadingMatch d p q) : DegreeLE d (glue p q) := by
  intro s high
  by_cases pivot : none ∈ s
  · have enough : d ≤ (s.eraseNone).card := by
      rw [Finset.card_eraseNone_of_mem pivot]
      omega
    simp [glue,pivot,match_ _ enough]
  · have small : p s.eraseNone = 0 := lp _ (by rwa [Finset.card_eraseNone_of_notMem pivot])
    simp [glue,pivot,small]

theorem cofactor_criterion (d : Nat) (bad : Set (Finset (Option I))) :
    HasCertificate d bad ↔
      ∃ p q : Polynomial I, DegreeLE d p ∧ DegreeLE d q ∧ LeadingMatch d p q ∧
        Vanishes (side bad false) p ∧ Vanishes (side bad true) q ∧
        ((∃ s, eval p s ≠ 0) ∨ ∃ s, eval q s ≠ 0) := by
  classical
  constructor
  · rintro ⟨w,small,vanishes,t,hit⟩
    refine ⟨cofactor w false,cofactor w true,cofactor_degree small false,
      cofactor_degree small true,cofactor_match small,?_,?_,?_⟩
    · intro s used
      rw [eval_cofactor]
      exact vanishes _ used
    · intro s used
      rw [eval_cofactor]
      exact vanishes _ used
    · have existsOne : eval (cofactor w (decide (none ∈ t))) t.eraseNone ≠ 0 := by
        rwa [eval_cofactor,withBit_decompose]
      by_cases pivot : none ∈ t
      · exact Or.inr ⟨t.eraseNone,by simpa [pivot] using existsOne⟩
      · exact Or.inl ⟨t.eraseNone,by simpa [pivot] using existsOne⟩
  · rintro ⟨p,q,lp,_,match_,zp,zq,hit⟩
    have both := glue_cofactor p q
    refine ⟨glue p q,glue_degree lp match_,?_,?_⟩
    · intro t used
      by_cases pivot : none ∈ t
      · have same : withBit true t.eraseNone = t := by simpa [pivot] using withBit_decompose t
        have seen : t.eraseNone ∈ side bad true := by change withBit true t.eraseNone ∈ bad; rwa [same]
        have zero := zq _ seen
        rwa [← both.2,eval_cofactor,same] at zero
      · have same : withBit false t.eraseNone = t := by simpa [pivot] using withBit_decompose t
        have seen : t.eraseNone ∈ side bad false := by change withBit false t.eraseNone ∈ bad; rwa [same]
        have zero := zp _ seen
        rwa [← both.1,eval_cofactor,same] at zero
    · rcases hit with ⟨s,hs⟩ | ⟨s,hs⟩
      · exact ⟨withBit false s,by rwa [← eval_cofactor,both.1]⟩
      · exact ⟨withBit true s,by rwa [← eval_cofactor,both.2]⟩

theorem parent_implies_child {d : Nat} {bad : Set (Finset (Option I))}
    (hit : HasCertificate d bad) : HasCertificate d (side bad false) ∨ HasCertificate d (side bad true) := by
  obtain ⟨p,q,lp,lq,_,zp,zq,yes⟩ := (cofactor_criterion d bad).mp hit
  exact yes.elim (fun hp => Or.inl ⟨p,lp,zp,hp⟩) (fun hq => Or.inr ⟨q,lq,zq,hq⟩)

theorem child_implies_parent_succ {d : Nat} {bad : Set (Finset (Option I))}
    (hit : HasCertificate d (side bad false) ∨ HasCertificate d (side bad true)) : HasCertificate (d+1) bad := by
  have weak {p : Polynomial I} (small : DegreeLE d p) : DegreeLE (d+1) p :=
    fun s h => small s (by omega)
  have no : Vanishes (side bad false) (0 : Polynomial I) := by intro s _; simp [eval]
  have yes : Vanishes (side bad true) (0 : Polynomial I) := by intro s _; simp [eval]
  apply (cofactor_criterion (d+1) bad).mpr
  rcases hit with ⟨p,lp,zp,hp⟩ | ⟨q,lq,zq,hq⟩
  · exact ⟨p,0,weak lp,fun _ _ => rfl,fun s h => lp s (by omega),zp,yes,Or.inl hp⟩
  · exact ⟨0,q,fun _ _ => rfl,weak lq,fun s h => (lq s (by omega)).symm,no,zq,Or.inr hq⟩

theorem minimum_step {d : Nat} {bad : Set (Finset (Option I))}
    (base : HasCertificate d (side bad false) ∨ HasCertificate d (side bad true))
    (minimal : ∀ e < d, ¬ HasCertificate e (side bad false) ∧ ¬ HasCertificate e (side bad true)) :
    Minimum d bad ∨ Minimum (d+1) bad := by
  classical
  have below : ∀ e < d, ¬ HasCertificate e bad :=
    fun e he h => (parent_implies_child h).elim (minimal e he).1 (minimal e he).2
  by_cases atD : HasCertificate d bad
  · exact Or.inl ⟨atD,below⟩
  · refine Or.inr ⟨child_implies_parent_succ base,fun e he => ?_⟩
    by_cases eq : e = d
    · exact eq ▸ atD
    · exact below e (by omega)

theorem no_degree_zero {bad : Set (Finset I)} (nonempty : bad.Nonempty) : ¬ HasCertificate 0 bad := by
  classical
  rintro ⟨p,small,vanishes,s,hit⟩
  have constant (t : Finset I) : eval p t = p ∅ := by
    unfold eval
    apply Finset.sum_eq_single ∅
    · intro u _ different
      exact small u (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr different))
    · intro absent
      exact (absent (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim
  obtain ⟨t,used⟩ := nonempty
  exact hit ((constant s).trans ((constant t).symm.trans (vanishes t used)))

end CanonicalResidual.PinSummary.MomentCofactor
