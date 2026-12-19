import ResidualFourChoiceThinTorsoClosure

/-! A directed chain where a single new block becomes binary per progressing round. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Serial

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def levelChoice {n : Nat} (r : Nat) (i : Fin n) (a : Choice) : Bool :=
  if i.val < r then a == (false,false) else if i.val = r then !a.2 else true

def chain (n r : Nat) : Edges n := fun i j a b =>
  levelChoice r i a && levelChoice r j b &&
    (if r ≤ i.val ∧ r ≤ j.val ∧ j.val = i.val + 1 then a.2 || !b.2 else true)

private theorem chain_menu (n r : Nat) (i : Fin n) :
    (menus (chain n r)).get i = choices.filter (levelChoice r i) := by
  change (Vector.ofFn (menu (chain n r)))[i.val]'i.isLt = _
  rw [Vector.getElem_ofFn]
  simp [menu,chain]

theorem chain_inner {n r : Nat} (i : Fin n) :
    i ∈ inner (menus (chain n r)) ↔ i.val ≤ r := by
  rw [inner_exact,chain_menu]
  by_cases before : i.val < r
  · simp [levelChoice,before,choices,show i.val ≤ r by omega]
  · by_cases atLevel : i.val = r
    · simp [levelChoice,atLevel,choices]
    · simp [levelChoice,before,atLevel,choices,show ¬ i.val ≤ r by omega]

private theorem insideReads {n r : Nat} (i : Fin n) (near : i ∈ inner (menus (chain n r))) (b : Bool) :
    levelChoice r i (choiceAt (menus (chain n r)) i b) = true ∧
      (choiceAt (menus (chain n r)) i b).2 = false := by
  have le := (chain_inner i).mp near
  by_cases before : i.val < r
  · have eq : (menus (chain n r)).get i = [(false,false)] := by
      rw [chain_menu]; simp [levelChoice,before,choices]
    cases b <;> simp [levelChoice,before,choiceAt,eq]
  · have atLevel : i.val = r := by omega
    have eq : (menus (chain n r)).get i = [(false,false),(true,false)] := by
      rw [chain_menu]; simp [levelChoice,atLevel,choices]
    cases b <;> simp [levelChoice,atLevel,choiceAt,eq]

private theorem outsideAllowed {n r : Nat} {i : Fin n} (hi : r < i.val) (a : Choice) :
    levelChoice r i a = true := by
  simp [levelChoice,show ¬ i.val < r by omega,show i.val ≠ r by omega]

private theorem sourceFrame (n r : Nat) (v : Nat → Bool) :
    (frame (chain n r) (menus (chain n r))).eval v = true := by
  apply (frame_eval ..).mpr
  intro i hi j hj
  have l := insideReads i hi (v i.val)
  have m := insideReads j hj (v j.val)
  simp [chain,l.1,m.1,m.2]

private theorem permits_near {n r : Nat} {i j : Fin n} (outer : r < i.val)
    (near : j ∈ inner (menus (chain n r))) (a : Choice) (b : Bool) :
    permits (chain n r) (menus (chain n r)) i a j b = true ↔
      (j.val = r ∧ i.val = r+1 → a.2 = false) := by
  have jle := (chain_inner j).mp near
  have h := insideReads j near b
  have noEdge : ¬ (r ≤ i.val ∧ r ≤ j.val ∧ j.val = i.val+1) := by omega
  have incoming : (r ≤ j.val ∧ r ≤ i.val ∧ i.val = j.val + 1) ↔ (j.val = r ∧ i.val = r+1) := by omega
  by_cases atNext : j.val = r ∧ i.val = r+1 <;>
    simp [permits,chain,noEdge,incoming,atNext,outsideAllowed outer a,h.1,h.2]

private theorem sourcePins {n r : Nat} {i : Fin n} (outer : r < i.val) (a : Choice) (v : Nat → Bool) :
    fits v (packet (chain n r) (menus (chain n r)) i a) ↔ (i.val = r+1 → a.2 = false) := by
  rw [packet_fits]
  constructor
  · intro all next
    let j : Fin n := ⟨r, by have bound := i.isLt; omega⟩
    have near : j ∈ inner (menus (chain n r)) := (chain_inner j).mpr le_rfl
    exact (permits_near outer near a _).mp (all j near) ⟨rfl,next⟩
  · intro allowed j near
    exact (permits_near outer near a _).mpr (fun both => allowed both.2)

private theorem sourceChoice {n r : Nat} (i : Fin n) (a : Choice) :
    validChoice (chain n r) i a ↔ levelChoice (r+1) i a = true := by
  by_cases near : i ∈ inner (menus (chain n r))
  · have le := (chain_inner i).mp near
    simp [validChoice,near,levelChoice,show i.val < r+1 by omega]
  · have outer : r < i.val := by
      have no : ¬ i.val ≤ r := fun le => near ((chain_inner i).mpr le)
      omega
    have selfEdge : chain n r i i a a = true := by simp [chain,outsideAllowed outer a]
    have support : ProjectedPins.Shared.check (build (base (chain n r)))
        (packet (chain n r) (menus (chain n r)) i a) = true ↔ (i.val = r+1 → a.2 = false) := by
      change ProjectedPins.Shared.check (build (frame (chain n r) (menus (chain n r))))
        (packet (chain n r) (menus (chain n r)) i a) = true ↔ _
      rw [fits_frame]
      constructor
      · rintro ⟨v,_,fits⟩
        exact (sourcePins outer a v).mp fits
      · intro allowed
        exact ⟨fun _ => false,sourceFrame n r _,(sourcePins outer a _).mpr allowed⟩
    by_cases next : i.val = r+1 <;>
      simp [validChoice,near,selfEdge,support,next,levelChoice,show ¬ i.val < r+1 by omega]

theorem chain_frame_live (n r : Nat) : (prepare (chain n r)).1 = true :=
  (fits_frame ..).mpr ⟨fun _ => false,sourceFrame n r _,by simp [fits]⟩

theorem chain_projects_next (n r : Nat) : projected (chain n r) = chain n (r+1) := by
  funext i j a b
  apply Bool.eq_iff_iff.mpr
  rw [projected_cell,sourceChoice,sourceChoice]
  by_cases hi : i ∈ inner (menus (chain n r))
  · have le := (chain_inner i).mp hi
    simp [chain,hi,show ¬ r+1 ≤ i.val by omega,Bool.and_eq_true]
  · by_cases hj : j ∈ inner (menus (chain n r))
    · have le := (chain_inner j).mp hj
      simp [chain,hj,show ¬ r+1 ≤ j.val by omega,Bool.and_eq_true]
    · have li : r < i.val := by
        have h : ¬ i.val ≤ r := fun h => hi ((chain_inner i).mpr h)
        omega
      have lj : r < j.val := by
        have h : ¬ j.val ≤ r := fun h => hj ((chain_inner j).mpr h)
        omega
      let p := packet (chain n r) (menus (chain n r)) i a
      let q := packet (chain n r) (menus (chain n r)) j b
      have join (ha : levelChoice (r+1) i a = true) (hb : levelChoice (r+1) j b = true) :
          cross (build (base (chain n r))) p q = true := by
        let v : Nat → Bool := fun _ => false
        have flags (i : Fin n) (h : r < i.val) (a : Choice) (yes : levelChoice (r+1) i a = true) :
            i.val = r+1 → a.2 = false := by
          intro e
          simpa [levelChoice,e] using yes
        have joined : fits v (p ++ q) := by
          intro l used
          exact (List.mem_append.mp used).elim ((sourcePins li a v).mpr (flags i li a ha) l)
            ((sourcePins lj b v).mpr (flags j lj b hb) l)
        have supported := (fits_frame (chain n r) (menus (chain n r)) (p++q)).mpr
          ⟨v,sourceFrame n r v,joined⟩
        exact ((check_components ..).mp supported).2.2
      simp only [hi,hj,or_self,false_or]
      have arc : (r+1 ≤ i.val ∧ r+1 ≤ j.val ∧ j.val = i.val+1) ↔
          (r ≤ i.val ∧ r ≤ j.val ∧ j.val = i.val+1) := by omega
      simp only [chain,arc,Bool.and_eq_true,outsideAllowed li a,outsideAllowed lj b,true_and]
      exact ⟨fun ⟨ha,hb,ok,_⟩ => ⟨⟨ha,hb⟩,ok⟩,
        fun ⟨⟨ha,hb⟩,ok⟩ => ⟨ha,hb,ok,join ha hb⟩⟩

theorem chain_progress {n r : Nat} (room : r+1 < n) :
    remaining (projected (chain n r)) < remaining (chain n r) := by
  unfold remaining
  have sub := projected_wide_subset (chain n r)
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨sub,?_⟩
  let i : Fin n := ⟨r+1,room⟩
  have was : i ∈ wideSet (chain n r) := (wideSet_mem ..).mpr (fun h => by
    have impossible := (chain_inner i).mp h
    exact (Nat.not_succ_le_self r) impossible)
  have gone : i ∉ wideSet (projected (chain n r)) := by
    rw [chain_projects_next]
    exact fun h => ((wideSet_mem ..).mp h) ((chain_inner i).mpr le_rfl)
  exact fun eq => gone (eq.symm ▸ was)

theorem chain_closeFuel {n r k : Nat} (room : r+k < n) :
    closeFuel k (chain n r) = some (chain n (r+k)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
      rw [closeFuel_succ,chain_frame_live,ite_eq_left rfl,
        ite_eq_left (chain_progress (by omega : r+1 < n)),chain_projects_next]
      rw [ih (by omega : r+1+k < n)]
      congr 2
      omega

theorem chain_next_wide {n r : Nat} (room : r+1 < n) :
    wideSet (chain n (r+1)) = (wideSet (chain n r)).erase ⟨r+1,room⟩ := by
  ext i
  simp only [wideSet_mem,chain_inner,Finset.mem_erase]
  have same : i = (⟨r+1,room⟩ : Fin n) ↔ i.val = r+1 :=
    ⟨fun eq => congrArg Fin.val eq,fun eq => by apply Fin.ext; exact eq⟩
  constructor
  · intro large
    exact ⟨fun eq => large (by have value := same.mp eq; omega),by omega⟩
  · rintro ⟨ne,large⟩ small
    exact ne (same.mpr (by omega))

private theorem chain_no_wide {n r : Nat} (last : n ≤ r+1) : wideSet (chain n r) = ∅ := by
  ext i
  simp only [wideSet_mem,chain_inner,Finset.notMem_empty,iff_false]
  have bounded := i.isLt
  omega

theorem chain_remaining_initial (n : Nat) : remaining (chain (n+1) 0) = n := by
  have scope : wideSet (chain (n+1) 0) = Finset.univ.erase (0 : Fin (n+1)) := by
    ext i
    simp only [wideSet_mem,chain_inner,Finset.mem_erase,Finset.mem_univ,and_true]
    have same : i = 0 ↔ i.val = 0 := ⟨fun eq => congrArg Fin.val eq,fun eq => by apply Fin.ext; exact eq⟩
    constructor
    · intro large eq
      exact large (by have value := same.mp eq; omega)
    · intro ne small
      exact ne (same.mpr (by omega))
  have card := Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin (n+1)))) (a := 0) (Finset.mem_univ _)
  rw [Finset.card_univ,Fintype.card_fin] at card
  rw [remaining,scope]
  omega

private theorem chain_full {n r k : Nat} (span : r+k+1 = n) :
    closeFuel (k+1) (chain n r) = some (chain n (r+k+1)) := by
  induction k generalizing r with
  | zero =>
      have oldEmpty : wideSet (chain n r) = ∅ := chain_no_wide (by omega)
      have nextEmpty : wideSet (chain n (r+1)) = ∅ := chain_no_wide (by omega)
      have stop : ¬ remaining (projected (chain n r)) < remaining (chain n r) := by
        simp [chain_projects_next,remaining,oldEmpty,nextEmpty]
      rw [closeFuel_succ,chain_frame_live,ite_eq_left rfl,ite_eq_right stop,chain_projects_next,Nat.add_zero]
  | succ k ih =>
      rw [closeFuel_succ,chain_frame_live,ite_eq_left rfl,
        ite_eq_left (chain_progress (by omega : r+1 < n)),chain_projects_next]
      rw [ih (r := r+1) (by omega)]
      congr 2
      omega

theorem chain_saturates (n : Nat) :
    saturate (chain (n+1) 0) = some (chain (n+1) (n+1)) := by
  rw [saturate,chain_remaining_initial]
  simpa using (chain_full (n := n+1) (r := 0) (k := n) (by omega))

theorem chain_needs_all_rounds {n k : Nat} (short : k ≤ n) :
    closeFuel k (chain (n+1) 0) ≠ saturate (chain (n+1) 0) := by
  rw [chain_closeFuel (show 0+k < n+1 by omega),chain_saturates]
  intro same
  have eq : chain (n+1) k = chain (n+1) (n+1) := by simpa using Option.some.inj same
  let i : Fin (n+1) := ⟨k, by omega⟩
  have old : chain (n+1) k i i (true,false) (true,false) = true := by
    simp [chain,levelChoice,i]
  have final : chain (n+1) (n+1) i i (true,false) (true,false) = false := by
    simp [chain,levelChoice,i,show k < n+1 by omega]
  exact Bool.false_ne_true (final.symm.trans (eq ▸ old))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Serial

