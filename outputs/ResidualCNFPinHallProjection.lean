import ResidualCNFPinHall

/-! A model of the retained rows lifts while fixing both the retained and protected names. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ConflictTransversal.ClassRelaxation (Color)
open ChoiceCapacity.HallCore
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)
open BoundaryStates (Fits)

def boundary (p : Problem) : List Nat := p.2 ++ (trim p).vars

theorem trim_projection (p : Problem) (a : Nat → Bool) :
    (trim p).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∈ boundary p, b v = a v) ∧ p.1.eval b = true := by
  classical
  constructor
  · intro model
    obtain ⟨d,core,upper,maximum,_,belongs⟩ := index_characterization p
    obtain ⟨select,distinct,offered⟩ := outside_matching upper maximum
    have witness (i : {i : Index p // i ∉ core}) : ∃ l : Literal Nat,
        l ∈ rowAt p i.1 ∧ select i = Sum.inl l.1 ∧ l.1 ∉ p.2 ∧
          Sum.inl l.1 ∉ neighbors (colors (encode p)) core := by
      have h := Finset.mem_sdiff.mp (offered i)
      obtain ⟨v,color,free,sign,seen⟩ := (row_color i.1 _).mp h.1
      exact ⟨(v,sign),seen,color,free,by rw [← color]; exact h.2⟩
    let lit (i : {i : Index p // i ∉ core}) := Classical.choose (witness i)
    have spec i := Classical.choose_spec (witness i)
    have injection : Function.Injective (fun i => (lit i).1) := by
      intro i j same
      apply distinct
      exact (spec i).2.1.trans ((congrArg Sum.inl same).trans (spec j).2.1.symm)
    let covered (v : Nat) : Prop := ∃ i, (lit i).1 = v
    let b (v : Nat) : Bool := if proof : covered v then (lit (Classical.choose proof)).2 else a v
    have fixed (v : Nat) (live : v ∈ boundary p) : b v = a v := by
      unfold b
      apply dite_eq_right
      rintro ⟨i,rfl⟩
      rcases List.mem_append.mp live with reserved | inCore
      · exact (spec i).2.2.1 reserved
      · obtain ⟨r,kept,s,seen⟩ := CNF.mem_vars.mp inCore
        obtain ⟨j,inside,eq⟩ := trim_rows.mp kept
        have member : Sum.inl (lit i).1 ∈ colors (encode p) j :=
          (row_color j _).mpr ⟨_,rfl,(spec i).2.2.1,s,eq.symm ▸ seen⟩
        exact (spec i).2.2.2 (Finset.mem_biUnion.mpr ⟨j,(belongs j).mp inside,member⟩)
    refine ⟨b,fixed,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨j,valid,rfl⟩ := List.mem_iff_getElem.mp used
    let i : Index p := ⟨j,(encode_length p).symm ▸ valid⟩
    change (rowAt p i).eval b = true
    by_cases inCore : i ∈ core
    · have kept : rowAt p i ∈ trim p := trim_rows.mpr ⟨i,(belongs i).mpr inCore,rfl⟩
      obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ kept)
      have active : l.1 ∈ boundary p := List.mem_append_right _ (CNF.mem_vars.mpr ⟨_,kept,l.2,hl⟩)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(fixed _ active).trans holds⟩
    · let job : {i : Index p // i ∉ core} := ⟨i,inCore⟩
      let l := lit job
      have assigned : b l.1 = l.2 := by
        have yes : covered l.1 := ⟨job,rfl⟩
        have same : Classical.choose yes = job := injection (Classical.choose_spec yes)
        unfold b
        rw [dite_eq_left yes,same]
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(spec job).1,assigned⟩
  · rintro ⟨b,agree,model⟩
    have val := CNF.eval_congr (φ := trim p) (fun v seen => agree v (List.mem_append_right _ seen))
    rw [← val]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (trim_subset p hr)

theorem trim_sat (p : Problem) : (trim p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,h⟩ := (trim_projection p a).mp model
    exact ⟨b,h⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(trim_projection p a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

abbrev Pinned := CNF Nat × Clause Nat

def pinRows (pins : Clause Nat) : CNF Nat := pins.map fun l => [l]

theorem pinRows_exact (pins : Clause Nat) (a : Nat → Bool) :
    (pinRows pins).eval a = true ↔ Fits a pins := by
  simp [pinRows,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval,Fits]

def pinned (p : Pinned) : CNF Nat := trim (p.1,p.2.map Prod.fst) ++ pinRows p.2

theorem pinned_exact (p : Pinned) : (pinned p).Satisfiable ↔
    ∃ a : Nat → Bool, p.1.eval a = true ∧ Fits a p.2 := by
  constructor
  · rintro ⟨a,model⟩
    rw [pinned,CNF.eval_append,Bool.and_eq_true] at model
    obtain ⟨b,agrees,original⟩ := (trim_projection (p.1,p.2.map Prod.fst) a).mp model.1
    exact ⟨b,original,fun l hl => (agrees _ (List.mem_append_left _ (List.mem_map_of_mem hl))).trans
      ((pinRows_exact p.2 a).mp model.2 l hl)⟩
  · rintro ⟨a,model,pins⟩
    have trimmed := (trim_projection (p.1,p.2.map Prod.fst) a).mpr ⟨a,fun _ _ => rfl,model⟩
    refine ⟨a,?_⟩
    rw [pinned,CNF.eval_append,Bool.and_eq_true]
    exact ⟨trimmed,(pinRows_exact p.2 a).mpr pins⟩

end CanonicalResidual.CNFPinHall
