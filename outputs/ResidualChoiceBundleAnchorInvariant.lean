import ResidualChoiceBundleAnchorCapacity

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor

open Interface (Cell)
open SemanticSupport.ChoiceMatching (decideMatch decideMatch_exact)

abbrev MenuPerm {α : Type} (a b : Group × List α) : Prop := a.1 = b.1 ∧ a.2.Perm b.2

private theorem sole_perm {xs ys : List Bundle} (same : xs.Perm ys) : sole? xs = sole? ys := by
  by_cases one : xs.length = 1
  · obtain ⟨x,h⟩ := List.length_eq_one_iff.mp one
    subst xs
    rw [← same.singleton_eq]
  · have other := same.length_eq.symm.trans_ne one
    simp [sole?,one,other]

theorem label_menu_perm (ls : Links) {a b : Cell} (same : MenuPerm a b) (offer : Offer) :
    label ls a offer = label ls b offer := by
  have contains : a.2.contains offer.2 = b.2.contains offer.2 :=
    Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem,same.2.mem_iff])
  have filtered : (a.2.filter (fun r => !ls.contains (offer,(b.1,r)))).Perm
      (b.2.filter (fun r => !ls.contains (offer,(b.1,r)))) := same.2.filter _
  simp only [label,same.1,contains,sole_perm filtered]

private theorem labeledMenu_perm (ls : Links) {a b c d : Cell}
    (anchors : MenuPerm a b) (rows : MenuPerm c d) :
    (labeledMenu ls a c).Perm (labeledMenu ls b d) := by
  simp only [labeledMenu,rows.1,label_menu_perm ls anchors]
  exact rows.2.filterMap _

theorem project_menu_perm (ls : Links) {a b : Cell} (anchors : MenuPerm a b)
    {s t : Family} (rows : List.Forall₂ MenuPerm s t) :
    List.Forall₂ MenuPerm (project ls a s) (project ls b t) := by
  induction rows with
  | nil => exact List.Forall₂.nil
  | @cons c d cs ds hc _ ih =>
    have menus := labeledMenu_perm ls anchors hc
    have guard : ((labeledMenu ls a c).length == c.2.length) =
        ((labeledMenu ls b d).length == d.2.length) := by
      rw [menus.length_eq,hc.2.length_eq]
    by_cases complete : ((labeledMenu ls b d).length == d.2.length) = true
    · simpa only [project,List.filterMap_cons,projectRow,guard,complete,ite_true] using
        (List.Forall₂.cons (R := MenuPerm) (a := (c.1,labeledMenu ls a c))
          (b := (d.1,labeledMenu ls b d)) ⟨hc.1,menus⟩ ih)
    · simpa only [project,List.filterMap_cons,projectRow,guard,complete,Bool.false_eq_true,ite_false] using ih

private theorem keys_equal {r s : List Row} (same : List.Forall₂ MenuPerm r s) :
    r.map Prod.fst = s.map Prod.fst := by
  induction same with
  | nil => rfl
  | cons head _ tail =>
    simp only [List.map_cons,head.1,tail]

private theorem entries_permuted {r s : List Row} (same : List.Forall₂ MenuPerm r s) :
    (entries r).Perm (entries s) := by
  induction same with
  | nil => rfl
  | @cons a b _ _ here _ tail =>
    unfold entries at tail ⊢
    rw [List.flatMap_cons,List.flatMap_cons,here.1]
    exact (here.2.map _).append tail

private theorem labels_permuted {r s : List Row} (same : List.Forall₂ MenuPerm r s) :
    List.Forall₂ List.Perm (labels r) (labels s) := by
  induction same with
  | nil => exact List.Forall₂.nil
  | cons head _ tail => exact List.Forall₂.cons (head.2.map Prod.snd) tail

private theorem matchable_forward {r s : List (List Bundle)} (same : List.Forall₂ List.Perm r s)
    (yes : ClassMatchable r) : ClassMatchable s := by
  obtain ⟨pick,inj,offered⟩ := yes
  let move : Fin s.length ≃ Fin r.length := finCongr same.length_eq.symm
  refine ⟨pick ∘ move,inj.comp move.injective,?_⟩
  intro i
  exact (same.get (move i).isLt i.isLt).subset (offered (move i))

private theorem matching_agrees {r s : List (List Bundle)} (same : List.Forall₂ List.Perm r s) :
    ClassMatchable r ↔ ClassMatchable s := by
  have flip : List.Forall₂ List.Perm s r := by
    induction same with
    | nil => exact List.Forall₂.nil
    | cons h _ ih => exact List.Forall₂.cons h.symm ih
  exact ⟨matchable_forward same,matchable_forward flip⟩

theorem attempt_menu_perm (ls : Links) {a b : Cell} (anchors : MenuPerm a b)
    {r s : Family} (rows : List.Forall₂ MenuPerm r s) :
    attempt ls a r = attempt ls b s := by
  have projected := project_menu_perm ls anchors rows
  have sameSafe : safe ls (project ls a r) = safe ls (project ls b s) :=
    Bool.eq_iff_iff.mpr (by simp only [safe,List.all_eq_true,(entries_permuted projected).mem_iff])
  have sameMatch : decideMatch (matching a.2 (project ls a r)) =
      decideMatch (matching b.2 (project ls b s)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decideMatch_exact,decideMatch_exact,matching,matching,
      matcher_exact _ (projected_labels_in_anchor ls a r),matcher_exact _ (projected_labels_in_anchor ls b s)]
    exact matching_agrees (labels_permuted projected)
  simp only [attempt,keys_equal projected,sameSafe,sameMatch]

private theorem width_permuted {r s : Family} (rows : List.Forall₂ MenuPerm r s) (k : Nat) :
    List.Forall₂ MenuPerm (Ordinal.widthCells r k) (Ordinal.widthCells s k) := by
  induction rows with
  | nil => exact List.Forall₂.nil
  | @cons a b r s h _ ih =>
    by_cases yes : a.2.length = k
    · have other : b.2.length = k := h.2.length_eq.symm.trans yes
      simpa [Ordinal.widthCells,yes,other] using (List.Forall₂.cons h ih)
    · have other : b.2.length ≠ k := fun eq => yes (h.2.length_eq.trans eq)
      simpa [Ordinal.widthCells,yes,other] using ih

private theorem probe_menu_perm (ls : Links) {a b : Cell} (anchors : MenuPerm a b)
    {r s : Family} (rows : List.Forall₂ MenuPerm r s) :
    probe (r,ls) a = probe (s,ls) b := by
  unfold probe
  rw [attempt_menu_perm ls anchors rows,anchors.2.length_eq]
  rw [attempt_menu_perm ls anchors (width_permuted rows b.2.length)]

private theorem counterpart {r s : Family} (same : List.Forall₂ MenuPerm r s) {a : Cell}
    (seen : a ∈ r) : ∃ b ∈ s, MenuPerm a b := by
  induction same with
  | nil => simp at seen
  | @cons c d r s hd _ ih =>
    rcases List.mem_cons.mp seen with rfl | next
    · exact ⟨d,List.mem_cons_self,hd⟩
    · obtain ⟨b,hb,menu⟩ := ih next
      exact ⟨b,List.mem_cons_of_mem _ hb,menu⟩

private theorem reject_forward (ls : Links) {r s : Family} (same : List.Forall₂ MenuPerm r s)
    (yes : reject (r,ls) = true) : reject (s,ls) = true := by
  obtain ⟨a,ha,probeYes⟩ := List.any_eq_true.mp yes
  obtain ⟨b,hb,similar⟩ := counterpart same ha
  exact List.any_eq_true.mpr ⟨b,hb,probe_menu_perm ls similar same ▸ probeYes⟩

theorem reject_menu_perm (ls : Links) {r s : Family} (same : List.Forall₂ MenuPerm r s) :
    reject (r,ls) = reject (s,ls) := by
  have flip : List.Forall₂ MenuPerm s r := by
    induction same with
    | nil => exact List.Forall₂.nil
    | cons h _ ih => exact List.Forall₂.cons ⟨h.1.symm,h.2.symm⟩ ih
  exact Bool.eq_iff_iff.mpr ⟨reject_forward ls same,reject_forward ls flip⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor
