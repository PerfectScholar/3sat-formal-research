import ResidualConsequenceClosure

/-! Redundant clauses cannot strengthen bounded refutation under single-clause subsumption. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (assumptions certifies)

def ValidRow (r : Clause Nat) : Prop := ∀ a : Nat → Bool, r.eval a = true

def Explained (f : CNF Nat) (r : Clause Nat) : Prop :=
  ValidRow r ∨ ∃ q ∈ f, q ⊆ r

def Subsumes (f g : CNF Nat) : Prop := ∀ r ∈ g, Explained f r

private theorem not_valid_empty : ¬ ValidRow [] := by
  intro h
  have no := h (fun _ => false)
  simp at no

private theorem not_valid_unit (l : Literal Nat) : ¬ ValidRow [l] := by
  intro h
  have no := h (fun _ => !l.2)
  simp only [Clause.eval_cons,Literal.eval,Clause.eval_nil,Bool.or_false] at no
  cases h : l.2 <;> simp [h] at no

theorem explained_mono {f g : CNF Nat} (sub : f ⊆ g) {r : Clause Nat}
    (h : Explained f r) : Explained g r :=
  h.elim Or.inl (fun ⟨q,hq,inside⟩ => .inr ⟨q,sub hq,inside⟩)

theorem explained_in {f : CNF Nat} {r : Clause Nat} (h : r ∈ f) : Explained f r :=
  .inr ⟨r,h,fun _ hl => hl⟩

theorem explained_eval {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (h : Explained f r) (satisfies : ∀ c ∈ f, c ⊆ r → c.eval a = true) : r.eval a = true := by
  rcases h with valid | ⟨c,hc,sub⟩
  · exact valid a
  · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (satisfies c hc sub)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,yes⟩

private theorem valid_restrict {r : Clause Nat} (h : ValidRow r) {v : Nat} {b : Bool}
    (miss : (v,b) ∉ r) : ValidRow (r.filter (· ≠ (v,!b))) := by
  intro a
  let updated := Function.update a v b
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (h updated)
  have diff : l.1 ≠ v := by
    intro eq
    have same : l.2 = b := by
      rw [show updated l.1 = b by simp [updated,eq]] at yes
      exact yes.symm
    have whole : l = (v,b) := Prod.ext eq same
    exact miss (whole ▸ hl)
  have kept : l ≠ (v,!b) := fun eq => diff (congrArg Prod.fst eq)
  have same : a l.1 = l.2 := by simpa [updated, Function.update_of_ne diff] using yes
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true kept⟩,same⟩

theorem Subsumes.restrict {f g : CNF Nat} (h : Subsumes f g) (v : Nat) (b : Bool) :
    Subsumes (f.restrict v b) (g.restrict v b) := by
  intro r seen
  obtain ⟨u,hu,miss,rfl⟩ := CNF.mem_restrict.mp seen
  rcases h u hu with valid | ⟨c,hc,sub⟩
  · exact .inl (valid_restrict valid miss)
  · refine .inr ⟨c.filter (· ≠ (v,!b)),CNF.mem_restrict.mpr ⟨c,hc,fun h => miss (sub h),rfl⟩,?_⟩
    intro l hl
    obtain ⟨one,two⟩ := List.mem_filter.mp hl
    exact List.mem_filter.mpr ⟨sub one,two⟩

private theorem restrict_nodup {f : CNF Nat} (h : ∀ r ∈ f, r.Nodup) (v : Nat) (b : Bool) :
    ∀ r ∈ f.restrict v b, r.Nodup := by
  intro r hr
  obtain ⟨c,hc,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (h c hc).filter _

private theorem nodup_subset_single {c : Clause Nat} {l : Literal Nat}
    (dup : c.Nodup) (sub : c ⊆ [l]) : c = [] ∨ c = [l] := by
  cases c with
  | nil => exact .inl rfl
  | cons a rest =>
    have eq : a = l := List.mem_singleton.mp (sub List.mem_cons_self)
    subst a
    cases rest with
    | nil => exact .inr rfl
    | cons b tail =>
      have eq : b = l := List.mem_singleton.mp (sub (List.mem_cons_of_mem _ List.mem_cons_self))
      subst b
      exact ((List.nodup_cons.mp dup).1 List.mem_cons_self).elim

theorem trace_of_subsumes {d : Nat} {g : CNF Nat} (h : Probe.Trace d g) :
    ∀ {f : CNF Nat}, Subsumes f g → (∀ r ∈ f, r.Nodup) → Probe.Trace d f := by
  induction h with
  | empty seen =>
    intro f h _
    rcases h [] seen with valid | ⟨c,hc,sub⟩
    · exact (not_valid_empty valid).elim
    · have empty : c = [] := List.eq_nil_of_subset_nil sub
      exact .empty (empty ▸ hc)
  | unit l seen _ ih =>
    intro f h distinct
    rcases h [l] seen with valid | ⟨c,hc,sub⟩
    · exact (not_valid_unit l valid).elim
    · rcases nodup_subset_single (distinct c hc) sub with rfl | rfl
      · exact .empty hc
      · exact .unit l hc (ih (h.restrict l.1 l.2) (restrict_nodup distinct l.1 l.2))
  | split v _ _ ih0 ih1 =>
    intro f h distinct
    exact .split v (ih0 (h.restrict v false) (restrict_nodup distinct v false))
      (ih1 (h.restrict v true) (restrict_nodup distinct v true))

theorem certifies_of_subsumes {f g : CNF Nat} (h : Subsumes f g)
    (distinct : ∀ r ∈ f, r.Nodup) {r : Clause Nat} (passed : certifies g r = true) :
    certifies f r = true := by
  have subsumes : Subsumes (assumptions r ++ f) (assumptions r ++ g) := by
    intro c hc
    rcases List.mem_append.mp hc with pin | live
    · exact explained_in (List.mem_append_left _ pin)
    · exact explained_mono (fun _ h => List.mem_append_right _ h) (h c live)
  have nodup : ∀ c ∈ assumptions r ++ f, c.Nodup := by
    intro c hc
    rcases List.mem_append.mp hc with pin | live
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pin
      simp
    · exact distinct c live
  exact Probe.trace_scan 2 _ (trace_of_subsumes (Probe.scan_trace 2 _ passed) subsumes nodup)

theorem explained_atRound (p : Input) (distinct : ∀ r ∈ p.1, r.Nodup)
    (width : ∀ r ∈ p.2.1, r.length ≤ 3)
    (probe : ∀ r : Clause Nat, r.length ≤ 3 → certifies p.1 r = true → Explained p.1 r)
    (affine : ∀ e : AffineEquation Nat, e.vars.length ≤ 3 →
      (∀ r ∈ AffineScopes.clauses e.vars e.rhs, Explained p.1 r) → ∀ a, e.Holds a)
    (i : Nat) :
    Subsumes p.1 (atRound p i) := by
  induction i with
  | zero => exact fun _ r => (List.not_mem_nil r).elim
  | succ i ih =>
    have covers : Subsumes p.1 (p.1 ++ atRound p i) := fun c hc =>
      (List.mem_append.mp hc).elim explained_in (ih c)
    have certify : ∀ r : Clause Nat, r.length ≤ 3 →
        certifies (p.1 ++ atRound p i) r = true → Explained p.1 r :=
      fun r small h => probe r small (certifies_of_subsumes covers distinct h)
    have equations (a : Nat → Bool) : (inferred p.2.2 (p.1 ++ atRound p i)).Holds a := by
      intro e he
      obtain ⟨small,rows⟩ := AffineScopes.checked_iff.mp (List.mem_filter.mp he).2
      apply affine e small _ a
      intro q hq
      have same : q.length = e.vars.length := by
        simpa only [List.length_map] using congrArg List.length (AffineScopes.scopes_of_clause hq)
      exact certify q (same.symm ▸ small) (rows q hq)
    rw [atRound_succ]
    intro r hr
    obtain ⟨offer,proof⟩ := List.mem_filter.mp hr
    change keepRow (p.1 ++ atRound p i) (atRound p i) (inferred p.2.2 (p.1 ++ atRound p i)) r = true at proof
    simp only [keepRow,Bool.or_eq_true,List.contains_iff_mem] at proof
    rcases proof with (prior | localProof) | affineProof
    · exact ih r prior
    · exact certify r (width r offer) localProof
    · exact .inl (fun a => affineImplies_sound affineProof (equations a))

theorem no_empty_atRound {p : Input} {i : Nat} (no : [] ∉ p.1)
    (kept : Subsumes p.1 (atRound p i)) : ([] : Clause Nat) ∉ atRound p i := by
  intro hit
  rcases kept [] hit with valid | ⟨c,hc,sub⟩
  · exact not_valid_empty valid
  · have eq := List.eq_nil_of_subset_nil sub
    exact no (eq ▸ hc)

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.certifies_of_subsumes
#print axioms CanonicalResidual.ConsequenceClosure.explained_atRound
