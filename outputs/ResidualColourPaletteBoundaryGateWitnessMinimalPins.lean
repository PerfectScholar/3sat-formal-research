import ResidualColourPaletteBoundaryGateWitnessSaturationNative

/-! Minimize a literal hitting set before checking its shared binary
compatibility table. Literal membership here is independent of truth values
of the underlying variables. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins

open Cslib.Logic.PL
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

abbrev Trial := (CNF Nat × Clause Nat) × Lit

def hit (q : Clause Nat × Clause Nat) : Bool := q.2.any fun l => q.1.contains l

def covers (q : CNF Nat × Clause Nat) : Bool := q.1.all fun r => hit (q.2,r)

def deletable (q : Trial) : Bool := covers (q.1.1,removeLiteral (q.1.2,q.2))

def trim (q : Trial) : Clause Nat :=
  if deletable q then removeLiteral (q.1.2,q.2) else q.1.2

def pick (rows : CNF Nat) : Clause Nat :=
  let pool := rows.flatten.dedup
  pool.foldl (fun kept l => trim ((rows,kept),l)) pool

def privateRow (q : Trial) : Option (Clause Nat) :=
  let released := removeLiteral (q.1.2,q.2)
  q.1.1.find? fun r => !hit (released,r)

def PrivateFor (pins : Clause Nat) (l : Lit) (r : Clause Nat) : Prop :=
  l ∈ r ∧ ∀ x ∈ r, x ∈ pins → x = l

theorem hit_exact {pins r : Clause Nat} : hit (pins,r) = true ↔ ∃ l ∈ r,l ∈ pins := by
  simp [hit]

theorem covers_exact {rs : CNF Nat} {pins : Clause Nat} :
    covers (rs,pins) = true ↔ ∀ r ∈ rs, ∃ l ∈ r,l ∈ pins := by
  simp only [covers,List.all_eq_true,hit_exact]

theorem covers_mono {rs : CNF Nat} {p q : Clause Nat} (sub : p ⊆ q)
    (all : covers (rs,p) = true) : covers (rs,q) = true := by
  apply covers_exact.mpr
  intro r hr
  obtain ⟨l,here,there⟩ := covers_exact.mp all r hr
  exact ⟨l,here,sub there⟩

theorem covers_pool_iff (rs : CNF Nat) :
    covers (rs,rs.flatten.dedup) = true ↔ [] ∉ rs := by
  constructor
  · intro yes empty
    obtain ⟨l,none,_⟩ := covers_exact.mp yes [] empty
    exact List.not_mem_nil none
  · intro nonempty
    apply covers_exact.mpr
    intro r hr
    rcases r with _ | ⟨l,rest⟩
    · exact (nonempty hr).elim
    · exact ⟨l,List.mem_cons_self,List.mem_dedup.mpr (List.mem_flatten.mpr ⟨_,hr,List.mem_cons_self⟩)⟩

theorem remove_mem {pins : Clause Nat} {l x : Lit} :
    x ∈ removeLiteral (pins,l) ↔ x ∈ pins ∧ x ≠ l := by simp [removeLiteral]

theorem deletable_mono {rs : CNF Nat} {p q : Clause Nat} {l : Lit} (sub : p ⊆ q)
    (yes : deletable ((rs,p),l) = true) : deletable ((rs,q),l) = true := by
  apply covers_mono _ yes
  intro r hr
  have entry := remove_mem.mp hr
  exact remove_mem.mpr ⟨sub entry.1,entry.2⟩

theorem trim_sublist (q : Trial) : (trim q).Sublist q.1.2 := by
  unfold trim
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem fold_sublist (rs : CNF Nat) (scan keep : Clause Nat) :
    (scan.foldl (fun pins l => trim ((rs,pins),l)) keep).Sublist keep := by
  induction scan generalizing keep with
  | nil => exact List.Sublist.refl _
  | cons l ls ih => exact (ih _).trans (trim_sublist _)

theorem pick_sublist (rs : CNF Nat) : (pick rs).Sublist rs.flatten.dedup := fold_sublist _ _ _

theorem pick_nodup (rs : CNF Nat) : (pick rs).Nodup :=
  (List.nodup_dedup _).sublist (pick_sublist rs)

private theorem trim_covers {rs : CNF Nat} {keep : Clause Nat} {l : Lit}
    (all : covers (rs,keep) = true) : covers (rs,trim ((rs,keep),l)) = true := by
  unfold trim
  split
  · assumption
  · exact all

private theorem fold_covers (rs : CNF Nat) (scan keep : Clause Nat)
    (all : covers (rs,keep) = true) :
    covers (rs,scan.foldl (fun pins l => trim ((rs,pins),l)) keep) = true := by
  induction scan generalizing keep with
  | nil => exact all
  | cons l ls ih => exact ih _ (trim_covers all)

theorem pick_covers {rs : CNF Nat} (nonempty : [] ∉ rs) : covers (rs,pick rs) = true :=
  fold_covers _ _ _ ((covers_pool_iff rs).mpr nonempty)

private theorem retained_after_scan (rs : CNF Nat) (scan keep : Clause Nat) :
    ∀ l ∈ scan, l ∈ scan.foldl (fun pins l => trim ((rs,pins),l)) keep →
      deletable ((rs,scan.foldl (fun pins l => trim ((rs,pins),l)) keep),l) = false := by
  induction scan generalizing keep with
  | nil => simp
  | cons q qs ih =>
    intro l scanned retained
    let after := trim ((rs,keep),q)
    let out := qs.foldl (fun pins l => trim ((rs,pins),l)) after
    change l ∈ out at retained
    change deletable ((rs,out),l) = false
    rcases List.mem_cons.mp scanned with same | later
    · subst l
      have inAfter := (fold_sublist rs qs after).subset retained
      have notHere : deletable ((rs,keep),q) ≠ true := by
        intro yes
        have never := remove_mem.mp (show q ∈ removeLiteral (keep,q) from by
          simpa only [after,trim,yes,ite_true] using inAfter)
        exact never.2 rfl
      have sub : out ⊆ keep := fun r hr =>
        (trim_sublist _).subset ((fold_sublist rs qs after).subset hr)
      exact Bool.eq_false_iff.mpr (fun yes => notHere (deletable_mono sub yes))
    · exact ih after _ later retained

theorem pick_irredundant {rs : CNF Nat} {l : Lit} (kept : l ∈ pick rs) :
    deletable ((rs,pick rs),l) = false :=
  retained_after_scan rs _ _ l ((pick_sublist rs).subset kept) kept

theorem privateRow_exact {rs : CNF Nat} {pins : Clause Nat} {l : Lit} {r : Clause Nat}
    (all : covers (rs,pins) = true) (chosen : privateRow ((rs,pins),l) = some r) :
    r ∈ rs ∧ PrivateFor pins l r := by
  have found : r ∈ rs := List.mem_of_find?_eq_some chosen
  have off : hit (removeLiteral (pins,l),r) = false := by
    simpa only [Bool.not_eq_true'] using List.find?_some chosen
  have onlyL : ∀ x ∈ r, x ∈ pins → x = l := by
    intro x inRow inPins
    by_contra different
    exact Bool.false_ne_true (off.symm.trans (hit_exact.mpr ⟨x,inRow,remove_mem.mpr ⟨inPins,different⟩⟩))
  obtain ⟨x,hr,hp⟩ := covers_exact.mp all r found
  exact ⟨found,onlyL x hr hp ▸ hr,onlyL⟩

theorem privateRow_exists {rs : CNF Nat} {pins : Clause Nat} {l : Lit}
    (essential : deletable ((rs,pins),l) = false) : (privateRow ((rs,pins),l)).isSome = true := by
  cases found : privateRow ((rs,pins),l) with
  | some => rfl
  | none =>
    have no : ∀ r ∈ rs, ¬ (!hit (removeLiteral (pins,l),r)) = true := List.find?_eq_none.mp found
    have all : covers (rs,removeLiteral (pins,l)) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      by_contra missing
      have hitFalse := Bool.eq_false_iff.mpr missing
      exact no r hr (by simp [hitFalse])
    exact (Bool.false_ne_true (essential.symm.trans all)).elim

theorem pick_private {rs : CNF Nat} {l : Lit} (nonempty : [] ∉ rs) (kept : l ∈ pick rs) :
    ∃ r ∈ rs, PrivateFor (pick rs) l r := by
  obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp (privateRow_exists (pick_irredundant kept))
  exact ⟨r,privateRow_exact (pick_covers nonempty) found⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins