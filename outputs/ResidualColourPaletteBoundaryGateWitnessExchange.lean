import ResidualColourPaletteBoundaryGateWitnessMinimalPinsNative

/-! A single substitution is decided from the affected private rows and
binary compatibility with the retained pins. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1350000

abbrev Probe := Oracle × CNF Nat × Clause Nat × Clause Nat
abbrev Move := Probe × Lit
abbrev Menu := Oracle × CNF Nat × Clause Nat × Clause Nat

def affected (q : CNF Nat × Clause Nat) : CNF Nat :=
  q.1.filter fun r => !hit (q.2,r)

def coversEach (q : CNF Nat × Lit) : Bool := q.1.all fun r => r.contains q.2

def fits (q : (Oracle × Clause Nat) × Lit) : Bool :=
  let (o,rs) := q.1
  let t := q.2
  !conflict (o,t,t) && rs.all (fun u => !conflict (o,t,u) && !conflict (o,u,t))

def menu (q : Move) : Menu :=
  let keep := removeLiteral (q.1.2.2.1,q.2)
  (q.1.1,affected (q.1.2.1,keep),keep,q.1.2.2.2)

def offer (q : Menu × Lit) : Bool :=
  coversEach (q.1.2.1,q.2) && fits ((q.1.1,q.1.2.2.1),q.2)

def repairMenu (q : Menu) : Bool :=
  !clashes (q.1,q.2.2.1) && q.2.2.2.any (fun t => offer (q,t))

def repair (q : Probe) : Bool := q.2.2.1.any (fun l => repairMenu (menu (q,l)))

theorem affected_exact {rs : CNF Nat} {pins : Clause Nat} {r : Clause Nat} :
    r ∈ affected (rs,pins) ↔ r ∈ rs ∧ hit (pins,r) = false := by
  simp [affected]

theorem coversEach_exact {rs : CNF Nat} {t : Lit} :
    coversEach (rs,t) = true ↔ ∀ r ∈ rs,t ∈ r := by
  simp [coversEach]

theorem replacement_covers_iff {rs : CNF Nat} {keep : Clause Nat} {t : Lit} :
    covers (rs,t :: keep) = true ↔ coversEach (affected (rs,keep),t) = true := by
  rw [covers_exact,coversEach_exact]
  constructor
  · intro covered r hr
    obtain ⟨used,missed⟩ := affected_exact.mp hr
    obtain ⟨l,hl,chosen⟩ := covered r used
    rcases List.mem_cons.mp chosen with rfl | old
    · exact hl
    · exact (Bool.false_ne_true (missed.symm.trans (hit_exact.mpr ⟨l,hl,old⟩))).elim
  · intro ok r hr
    cases found : hit (keep,r)
    · exact ⟨t,ok r (affected_exact.mpr ⟨hr,found⟩),List.mem_cons_self⟩
    · obtain ⟨l,hl,old⟩ := hit_exact.mp found
      exact ⟨l,hl,List.mem_cons_of_mem _ old⟩

theorem affected_private_iff {rs : CNF Nat} {pins : Clause Nat} {l : Lit} {r : Clause Nat}
    (cover : covers (rs,pins) = true) :
    r ∈ affected (rs,removeLiteral (pins,l)) ↔ r ∈ rs ∧ PrivateFor pins l r := by
  rw [affected_exact]
  apply and_congr_right
  intro original
  constructor
  · intro missed
    have onlyL : ∀ x ∈ r,x ∈ pins → x = l := by
      intro x inRow selected
      by_contra apart
      exact Bool.false_ne_true
        (missed.symm.trans (hit_exact.mpr ⟨x,inRow,remove_mem.mpr ⟨selected,apart⟩⟩))
    obtain ⟨x,hx,hp⟩ := covers_exact.mp cover r original
    exact ⟨onlyL x hx hp ▸ hx,onlyL⟩
  · intro onlyL
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨x,inRow,chosen⟩ := hit_exact.mp yes
    obtain ⟨inPins,apart⟩ := remove_mem.mp chosen
    exact apart (onlyL.2 x inRow inPins)

theorem conflict_free_iff {o : Oracle} {pins : Clause Nat} :
    clashes (o,pins) = false ↔ ∀ l ∈ pins, ∀ m ∈ pins, conflict (o,l,m) = false := by
  constructor
  · intro clean l hl m hm
    apply Bool.eq_false_iff.mpr
    intro bad
    exact Bool.false_ne_true (clean.symm.trans (clashes_exact.mpr ⟨l,hl,m,hm,bad⟩))
  · intro clean
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨l,hl,m,hm,edge⟩ := clashes_exact.mp bad
    exact Bool.false_ne_true ((clean l hl m hm).symm.trans edge)

theorem fits_exact {o : Oracle} {keep : Clause Nat} {t : Lit} :
    fits ((o,keep),t) = true ↔
      conflict (o,t,t) = false ∧ ∀ u ∈ keep,conflict (o,t,u) = false ∧ conflict (o,u,t) = false := by
  simp only [fits,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]

theorem replacement_compatible_iff {o : Oracle} {keep : Clause Nat} {t : Lit} :
    clashes (o,t :: keep) = false ↔ clashes (o,keep) = false ∧ fits ((o,keep),t) = true := by
  simp only [conflict_free_iff,fits_exact]
  constructor
  · intro clean
    refine ⟨fun l hl m hm => clean l (List.mem_cons_of_mem _ hl) m (List.mem_cons_of_mem _ hm),
      clean t List.mem_cons_self t List.mem_cons_self,?_⟩
    intro u hu
    exact ⟨clean t List.mem_cons_self u (List.mem_cons_of_mem _ hu),
      clean u (List.mem_cons_of_mem _ hu) t List.mem_cons_self⟩
  · rintro ⟨clean,self,other⟩ x hx y hy
    rcases List.mem_cons.mp hx with rfl | inX
    · rcases List.mem_cons.mp hy with rfl | inY
      · exact self
      · exact (other y inY).1
    · rcases List.mem_cons.mp hy with rfl | inY
      · exact (other x inX).2
      · exact clean x inX y inY

theorem repair_exact {q : Probe} :
    repair q = true ↔
      ∃ l ∈ q.2.2.1,∃ t ∈ q.2.2.2,
        covers (q.2.1,t :: removeLiteral (q.2.2.1,l)) = true ∧
        clashes (q.1,t :: removeLiteral (q.2.2.1,l)) = false := by
  simp only [repair,repairMenu,menu,List.any_eq_true,offer,Bool.and_eq_true,Bool.not_eq_true',
    replacement_covers_iff,replacement_compatible_iff]
  constructor
  · rintro ⟨l,hl,old,t,ht,coversAll,fitsAll⟩
    exact ⟨l,hl,t,ht,coversAll,old,fitsAll⟩
  · rintro ⟨l,hl,t,ht,coversAll,old,fitsAll⟩
    exact ⟨l,hl,old,t,ht,coversAll,fitsAll⟩

theorem repair_sound {b rows : CNF Nat} {pins alphabet : Clause Nat} (thin : Binary b)
    (live : b.Satisfiable) (yes : repair (build b,rows,pins,alphabet) = true) :
    (b ++ rows).Satisfiable := by
  obtain ⟨l,hl,t,ht,cover,clean⟩ := repair_exact.mp yes
  exact cover_extends thin live cover clean

def repairCatalog (q : Oracle × CNF Nat × Clause Nat) : Bool :=
  repair (q.1,q.2.1,q.2.2,q.2.1.flatten.dedup)

def checkWithRepair (q : Oracle × CNF Nat) : Option Bool :=
  if q.2.contains [] then some false else
    let pins := pick q.2
    if clashes (q.1,pins) && !repairCatalog (q.1,q.2,pins) then none else some true

theorem checkWithRepair_exact {b rows : CNF Nat} (thin : Binary b) (live : b.Satisfiable)
    {answer : Bool} (seen : checkWithRepair (build b,rows) = some answer) :
    answer = true ↔ (b ++ rows).Satisfiable := by
  unfold checkWithRepair at seen
  split at seen
  · rename_i empt
    obtain rfl : false = answer := Option.some.inj seen
    refine iff_of_false (by decide) ?_
    rintro ⟨a,model⟩
    exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp model []
      (List.mem_append_right _ (List.contains_iff_mem.mp empt)))
  · rename_i noEmpty
    dsimp only at seen
    split at seen
    · contradiction
    · rename_i possible
      obtain rfl : true = answer := Option.some.inj seen
      refine iff_of_true rfl ?_
      cases edge : clashes (build b,pick rows)
      · exact cover_extends thin live (pick_covers (fun found => noEmpty (List.contains_iff_mem.mpr found))) edge
      · have yes : repairCatalog (build b,rows,pick rows) = true := by
          simpa [edge] using possible
        exact repair_sound thin live yes

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange