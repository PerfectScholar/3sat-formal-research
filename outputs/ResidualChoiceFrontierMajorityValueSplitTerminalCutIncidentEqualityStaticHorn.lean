import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityStaticGround
import CslibFrontier.Computability.Complexity.Problems.HornSAT

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static.Ground

open Cslib.Logic.PL Cslib.Complexity

def atom : Fact → Nat
  | .equal p x => Nat.pair 0 (Nat.pair p x)
  | .marked p t x => Nat.pair 1 (Nat.pair p (Nat.pair t x))

theorem atom_injective : Function.Injective atom := by
  intro a b same
  cases a <;> cases b <;> simp [atom,Nat.pair_eq_pair] at same ⊢ <;> exact same

def emit (r : Rule) : Clause Nat := (atom r.2,true) :: r.1.map (fun a => (atom a,false))

def formula (q : Query) : CNF Nat := (program q).map emit

theorem emit_horn (r : Rule) : (emit r).IsHorn := by
  simp [Clause.IsHorn,emit,List.filter_map]

theorem formula_horn (q : Query) : (formula q).IsHorn := by
  intro c listed
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp listed
  exact emit_horn r

theorem emit_exact (r : Rule) (a : Nat → Bool) :
    (emit r).eval a = true ↔ Holds (fun x => a (atom x) = true) r := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,listed,live⟩ all
    rcases List.mem_cons.mp listed with same | hit
    · subst l
      exact live
    · obtain ⟨x,used,rfl⟩ := List.mem_map.mp hit
      exact Bool.noConfusion ((all x used).symm.trans live)
  · intro infer
    by_cases all : ∀ x ∈ r.1, a (atom x) = true
    · exact ⟨(atom r.2,true),List.mem_cons_self,infer all⟩
    · push Not at all
      obtain ⟨x,used,off⟩ := all
      exact ⟨(atom x,false),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,used,rfl⟩),
        Bool.eq_false_iff.mpr off⟩

theorem formula_exact (q : Query) (a : Nat → Bool) :
    (formula q).eval a = true ↔ Closed q (fun x => a (atom x) = true) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro valid r used
    exact (emit_exact r a).mp (valid (emit r) (List.mem_map_of_mem used))
  · intro closed c listed
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp listed
    exact (emit_exact r a).mpr (closed r used)

theorem formula_satisfiable (q : Query) : (formula q).Satisfiable :=
  ⟨fun _ => true,(formula_exact q _).mpr (fun _ _ _ => rfl)⟩

def forceFormula (f : CNF Nat) : List Nat := HornSAT.forced f (f.numVars+1)

def forced : Query → List Nat := forceFormula ∘ formula

theorem forced_exact {q : Query} {a : Fact} (used : OnKeys q a) :
    (forced q).contains (atom a) = true ↔ Derives q.1 a := by
  unfold forced Function.comp forceFormula
  change HornSAT.assignment (formula q) (atom a) = true ↔ _
  have least := HornSAT.isLeast_assignment (formula_horn q) (formula_satisfiable q)
  constructor
  · intro live
    classical
    let nameValue (n : Nat) : Bool := Decidable.decide (∃ b : Fact, atom b = n ∧ Derives q.1 b)
    have read (b : Fact) : nameValue (atom b) = true ↔ Derives q.1 b := by
      simp only [nameValue,decide_eq_true_eq,atom_injective.eq_iff]
      exact ⟨fun ⟨c,h,proof⟩ => h ▸ proof,fun proof => ⟨b,rfl,proof⟩⟩
    have close : Closed q (fun b => nameValue (atom b) = true) := by
      intro r listed premises
      exact (read _).mpr (derives_closed q r listed (fun b hb => (read b).mp (premises b hb)))
    have lower := least.2 (show (formula q).eval nameValue = true from (formula_exact q _).mpr close) (atom a)
    rw [live] at lower
    have isTrue : nameValue (atom a) = true := by
      cases h : nameValue (atom a) with
      | false => exact False.elim ((by decide : ¬ (true ≤ false)) (h ▸ lower))
      | true => rfl
    exact (read a).mp isTrue
  · intro inference
    exact (entailed_exact used).mpr inference _ ((formula_exact q _).mp least.1)

def leastName (ns table : List Nat) (p : Nat) : Nat :=
  (ns.filter (fun x => table.contains (atom (.equal p x)))).foldl min p

private theorem foldLeast (xs : List Nat) (p : Nat) :
    (xs.foldl min p = p ∨ xs.foldl min p ∈ xs) ∧
      xs.foldl min p ≤ p ∧ ∀ x ∈ xs, xs.foldl min p ≤ x := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨whereIs,small,left⟩ := ih (min p x)
    refine ⟨?_,small.trans (min_le_left ..),?_⟩
    · rcases whereIs with same | inTail
      · by_cases order : p ≤ x
        · exact Or.inl (same.trans (min_eq_left order))
        · exact Or.inr (List.mem_cons.mpr (Or.inl (same.trans (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge order))))))
      · exact Or.inr (List.mem_cons_of_mem _ inTail)
    · intro y listed
      rcases List.mem_cons.mp listed with rfl | used
      · exact small.trans (min_le_right ..)
      · exact left y used

theorem leastName_exact {q : Query} {p : Nat} (used : p ∈ keys q) :
    leastName (keys q) (forced q) p = representative q.1 p := by
  let live := (keys q).filter fun x => (forced q).contains (atom (.equal p x))
  have member : representative q.1 p ∈ live := by
    have same := representative_member q.1 p
    have there := representative_active used
    exact List.mem_filter.mpr ⟨there,(forced_exact (a := .equal p (representative q.1 p))
      ⟨used,there⟩).mpr same⟩
  obtain ⟨whereIs,_,small⟩ := foldLeast live p
  change live.foldl min p = representative q.1 p
  apply Nat.le_antisymm (small _ member)
  rcases whereIs with same | there
  · rw [same]
    exact representative_le (f := q.1) (.reflexive p)
  · obtain ⟨listed,inferred⟩ := List.mem_filter.mp there
    exact representative_le ((forced_exact (a := .equal p (live.foldl min p)) ⟨used,listed⟩).mp inferred)

def readout (v : Query × (List Nat × List Nat)) : Query :=
  let ρ := leastName v.2.1 v.2.2
  (Ports.Closure.cleaned (v.1.1.map (Pivot.rename ρ)),ρ v.1.2.1,ρ v.1.2.2)

def run : Query → Query := readout ∘ (fun q => (q,keys q,forced q))

theorem run_exact (q : Query) : run q = IncidentEquality.core q := by
  rw [← normalize_eq_core]
  have agree (x : Nat) (used : x ∈ keys q) := leastName_exact used
  have rows : q.1.map (Pivot.rename (leastName (keys q) (forced q))) =
      q.1.map (Pivot.rename (representative q.1)) := by
    apply List.map_congr_left
    rintro ⟨x,y,z⟩ used
    have one (n : Nat) (named : n ∈ Pivot.rowNames (x,y,z)) : n ∈ keys q :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(x,y,z),used,named⟩))
    dsimp only [Pivot.rename]
    rw [agree x (one x (by simp [Pivot.rowNames])),agree y (one y (by simp [Pivot.rowNames])),
      agree z (one z (by simp [Pivot.rowNames]))]
  unfold run Function.comp readout normalize
  dsimp only
  rw [rows,agree _ List.mem_cons_self,agree _ (List.mem_cons_of_mem _ List.mem_cons_self)]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static.Ground
