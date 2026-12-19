import ResidualPhaseChoicePath

namespace CanonicalResidual.ProjectionWidth.ChoicePath

open Cslib.Logic.PL
open BoundaryStates (Fits PairTests extendFromPairTests)
open BinaryAffine (Lit summary blocked binaryCore boundary)

theorem unblocked_iff {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} (scope : ∀ l ∈ pins, Unate.flip l ∈ names) :
    blocked (summary base names) pins = false ↔ ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins := by
  classical
  exact Bool.eq_false_iff.trans ((not_congr (BinaryAffine.summary_blocks_iff wide scope)).trans not_not)

private theorem fit_cons (a : Nat → Bool) (l : Lit) (ls : List Lit) :
    Fits a (l::ls) ↔ a l.1 = l.2 ∧ Fits a ls := by
  simp [Fits]

private theorem pair_fit (a : Nat → Bool) (l k : Lit) :
    Fits a [l,k] ↔ a l.1 = l.2 ∧ a k.1 = k.2 := by simp [Fits]

private theorem selected_model {q : Query} {rows : CNF Nat} {picks : List Lit}
    (path : Selection q rows picks) (a : Nat → Bool) (fit : Fits a picks) : rows.eval a = true := by
  induction path with
  | nil => rfl
  | cons member _ _ _ ih =>
    have parts := (fit_cons ..).mp fit
    exact Bool.and_eq_true_iff.mpr ⟨(Clause.eval_eq_true_iff ..).mpr ⟨_,member,parts.1⟩,ih parts.2⟩

/-- The separator test certifies that every nonadjacent pair of rows is compatible.
    Along such an order, retaining only the viable options of the next row is exact. -/
theorem possible_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} {rows : CNF Nat}
    (sourceScope : ∀ r ∈ rows, ∀ l ∈ r, Unate.flip l ∈ names)
    (pinsScope : ∀ l ∈ pins, Unate.flip l ∈ names)
    (order : ordered (summary base names) rows = true) :
    possible (summary base names,pins) rows = true ↔
      ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ rows.eval a = true := by
  let table := summary base names
  let q : Query := (table,pins)
  have openPins := unblocked_iff wide pinsScope
  have openSingle (l : Lit) (scope : Unate.flip l ∈ names) := unblocked_iff wide
    (pins := l::pins) (fun k hk => (List.mem_cons.mp hk).elim (fun eq => eq.symm ▸ scope) (pinsScope k))
  have openPair (l k : Lit) (ls : Unate.flip l ∈ names) (ks : Unate.flip k ∈ names) :=
    unblocked_iff wide (names := names) (pins := [l,k]) (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ls
      · cases List.mem_singleton.mp hu
        exact ks)
  let witness (ls : List Lit) := ∃ a : Nat → Bool, base.eval a = true ∧ Fits a ls
  have shrink {xs ys : List Lit} (sub : xs ⊆ ys) (h : witness ys) : witness xs := by
    obtain ⟨a,good,fit⟩ := h
    exact ⟨a,good,fun l hl => fit l (sub hl)⟩
  change possible q rows = true ↔ _
  constructor
  · intro pass
    obtain ⟨pinCheck,picks,path⟩ := (possible_iff q rows).mp pass
    have pinsFit : witness pins := openPins.mp pinCheck
    have optionScope (l : Lit) (used : l ∈ picks) : Unate.flip l ∈ names := by
      obtain ⟨r,lr,hl⟩ := selected_in_rows path l used
      exact sourceScope r lr l hl
    have modelsSingle (l : Lit) (used : l ∈ picks) : witness (l::pins) :=
      (openSingle l (optionScope l used)).mp ((Iff.of_eq (Bool.not_eq_true' _)).mp (selected_live path l used))
    let relation (l k : Lit) := witness [l,k]
    let symmetry : Std.Symm relation := ⟨fun l k hk => shrink (by simp [List.subset_def,or_comm]) hk⟩
    have pairwise : picks.Pairwise relation := List.Pairwise.imp_of_mem (by
      intro l k hl hk ok
      exact (openPair l k (optionScope l hl) (optionScope k hk)).mp ((Iff.of_eq (Bool.not_eq_true' _)).mp ok))
      (selected_pairs path order)
    have diagonal (l : Lit) (hl : l ∈ picks) : relation l l :=
      shrink (by simp [List.subset_def]) (modelsSingle l hl)
    have modelsPair (l k : Lit) (hl : l ∈ picks ++ pins) (hk : k ∈ picks ++ pins) : witness [l,k] := by
      rcases List.mem_append.mp hl with lChoice | lPin <;> rcases List.mem_append.mp hk with kChoice | kPin
      · exact pairwise.forall_of_forall diagonal lChoice kChoice
      · exact shrink (by simp [List.subset_def,kPin]) (modelsSingle l lChoice)
      · exact shrink (by simp [List.subset_def,lPin]) (modelsSingle k kChoice)
      · exact shrink (by simp [List.subset_def,lPin,kPin]) pinsFit
    have pairTests : PairTests (fun a : Nat → Bool => base.eval a = true) (picks ++ pins) := by
      intro check size inside
      rcases check with _ | ⟨l,_ | ⟨k,_ | ⟨m,rest⟩⟩⟩
      · exact shrink (List.nil_subset pins) pinsFit
      · have h := inside l List.mem_cons_self
        exact shrink (by simp [List.subset_def]) (modelsPair l l h h)
      · exact modelsPair l k (inside l (by simp)) (inside k (by simp))
      · simp at size
    obtain ⟨a,yes,fit⟩ := extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority base wide) _ pairTests
    exact ⟨a,yes,fun l hl => fit l (List.mem_append_right _ hl),
      selected_model path a (fun l hl => fit l (List.mem_append_left _ hl))⟩
  · rintro ⟨a,yes,fit,model⟩
    apply (possible_iff q rows).mpr
    refine ⟨openPins.mpr ⟨a,yes,fit⟩,?_⟩
    have build (part : CNF Nat) (sub : part ⊆ rows) (hm : part.eval a = true) :
        ∃ picks, Selection q part picks ∧ Fits a picks := by
      induction part with
      | nil => exact ⟨[],.nil,by simp [Fits]⟩
      | cons r rs ih =>
        rw [CNF.eval_cons,Bool.and_eq_true] at hm
        obtain ⟨l,used,holds⟩ := (Clause.eval_eq_true_iff ..).mp hm.1
        obtain ⟨after,path,agrees⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) hm.2
        have scope := sourceScope r (sub List.mem_cons_self) l used
        have good : live q l = true := (Iff.of_eq (Bool.not_eq_true' _)).mpr
          ((openSingle l scope).mpr ⟨a,yes,(fit_cons ..).mpr ⟨holds,fit⟩⟩)
        refine ⟨l::after,.cons used good (fun k hk => ?_) path,(fit_cons ..).mpr ⟨holds,agrees⟩⟩
        have member := List.mem_of_head? hk
        obtain ⟨s,hs,inside⟩ := selected_in_rows path k member
        have kScope := sourceScope s (sub (List.mem_cons_of_mem _ hs)) k inside
        exact (Iff.of_eq (Bool.not_eq_true' _)).mpr ((openPair l k scope kScope).mpr
          ⟨a,yes,(pair_fit ..).mpr ⟨holds,agrees k member⟩⟩)
    obtain ⟨chosen,path,_⟩ := build rows (fun _ h => h) model
    exact ⟨chosen,path⟩

theorem possible_input {f : CNF Nat} (ok : ordered (BinaryAffine.setup f).2 (remaining f) = true) :
    possible ((BinaryAffine.setup f).2,[]) (remaining f) = true ↔ f.Satisfiable := by
  have scope : ∀ r ∈ remaining f, ∀ l ∈ r, Unate.flip l ∈ boundary f := by
    intro r hr l hl
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))
  change possible (summary (binaryCore f) (boundary f),[]) (remaining f) = true ↔ f.Satisfiable
  rw [possible_exact (pins := []) (BinaryAffine.binaryCore_width f) scope (by simp) ok]
  constructor
  · rintro ⟨a,base,_,later⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    by_cases bin : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,by simp [bin]⟩)
    · exact (CNF.eval_eq_true_iff ..).mp later r (List.mem_filter.mpr ⟨hr,by simp [Nat.lt_of_not_ge bin]⟩)
  · rintro ⟨a,yes⟩
    have part := (CNF.eval_eq_true_iff ..).mp yes
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1),by simp [Fits],
      (CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1)⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (done : attempt f = some b) : b = true ↔ ¬ f.Satisfiable := by
  change (if ordered (BinaryAffine.setup f).2 (remaining f) then
    some (!possible ((BinaryAffine.setup f).2,[]) (remaining f)) else none) = some b at done
  split at done
  · rename_i ok
    have eq := Option.some.inj done
    rw [← eq,Bool.not_eq_true']
    exact Bool.eq_false_iff.trans (not_congr (possible_input ok))
  · contradiction

theorem refute_exact {f : CNF Nat} {b : Bool} (done : refute f = some b) : b = true ↔ ¬ f.Satisfiable := by
  cases prior : attempt f with
  | none => exact BinaryAffine.refute_exact (by simpa [refute,prior] using done)
  | some bit =>
    have eq : bit = b := by simpa [refute,prior] using done
    subst b
    exact attempt_exact prior

end CanonicalResidual.ProjectionWidth.ChoicePath

#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.possible_exact
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.refute_exact
