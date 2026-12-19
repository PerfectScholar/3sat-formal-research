import ResidualBinaryTorsoUnitConsequences

/-! A feasible binary context implies a row already in the base, or forces
one of the row's literals. The row itself may have arbitrary width. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.ImpliedRows

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open PropagationRepair (opposite)
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact clauseCheck_poly)
open UnitConsequences (Forces local_extension_iff query query_exact)

set_option maxHeartbeats 1650000

abbrev Feasible := UnitConsequences.Feasible

private theorem carries {k j : Clause Nat} (sub : k ⊆ j) {f : CNF Nat} (model : Feasible f j) :
    Feasible f k := by
  obtain ⟨a,base,known⟩ := model
  exact ⟨a,base,fun l hl => known l (sub hl)⟩

theorem join_feasible {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {k j : Clause Nat}
    (left : Feasible f k) (right : Feasible f j) (cross : ∀ p ∈ k,∀ q ∈ j,Feasible f [p,q]) :
    Feasible f (k ++ j) := by
  apply (local_extension_iff width _).mpr
  intro small size inside
  rcases small with _ | ⟨p,_ | ⟨q,rest⟩⟩
  · exact carries (List.nil_subset _) left
  · rcases List.mem_append.mp (inside List.mem_cons_self) with l | r
    · exact carries (by simpa using l) left
    · exact carries (by simpa using r) right
  · have noTail : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
    subst rest
    obtain l | r := List.mem_append.mp (inside List.mem_cons_self)
    all_goals obtain l' | r' := List.mem_append.mp (inside (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact carries (by simp [List.cons_subset,l,l']) left
    · exact cross p l q r'
    · exact carries (by simp [List.cons_subset]) (cross q l' p r)
    · exact carries (by simp [List.cons_subset,r,r']) right

private theorem flips_value (l : Literal Nat) (a : Nat → Bool) :
    a (opposite l).1 = (opposite l).2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,s⟩
  change a v = !s ↔ a v ≠ s
  cases s <;> cases a v <;> decide

theorem row_false_iff (r : Clause Nat) (a : Nat → Bool) :
    r.eval a = false ↔ Holds (r.map opposite) a := by
  constructor
  · intro off l used
    obtain ⟨q,inRow,rfl⟩ := List.mem_map.mp used
    apply (flips_value q a).mpr
    intro on
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨q,inRow,on⟩
    rw [off] at yes
    cases yes
  · intro known
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨q,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (flips_value q a).mp (known (opposite q) (List.mem_map_of_mem inRow)) on

def ForcesRow (f : CNF Nat) (k r : Clause Nat) : Prop :=
  ∀ a : Nat → Bool,f.eval a = true → Holds k a → r.eval a = true

private theorem base_forces_iff {f : CNF Nat} (r : Clause Nat) :
    ForcesRow f [] r ↔ ¬ Feasible f (r.map opposite) := by
  constructor
  · rintro forced ⟨a,model,denies⟩
    have yes := forced a model (fun _ h => (List.not_mem_nil h).elim)
    rw [(row_false_iff r a).mpr denies] at yes
    cases yes
  · intro fail a model _
    apply Bool.eq_true_of_not_eq_false
    exact fun off => fail ⟨a,model,(row_false_iff r a).mp off⟩

theorem contextual_row_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {k : Clause Nat} (feasible : Feasible f k) (r : Clause Nat) :
    ForcesRow f k r ↔ ForcesRow f [] r ∨ ∃ l ∈ r,Forces f k l := by
  classical
  constructor
  · intro forced
    by_contra no
    have excludes := not_or.mp no
    have denied : Feasible f (r.map opposite) := by
      by_contra no
      exact excludes.1 ((base_forces_iff r).mpr no)
    have cross (p : Literal Nat) (hp : p ∈ k) (q : Literal Nat) (hq : q ∈ r.map opposite) :
        Feasible f [p,q] := by
      obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp hq
      have forbidden : ¬ Forces f k l := fun valid => excludes.2 ⟨l,inRow,valid⟩
      unfold Forces at forbidden
      push Not at forbidden
      obtain ⟨a,model,known,opposed⟩ := forbidden
      refine ⟨a,model,?_⟩
      intro x loc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at loc
      rcases loc with rfl | rfl
      · exact known x hp
      · exact (flips_value l a).mpr opposed
    obtain ⟨a,base,all⟩ := join_feasible width feasible denied cross
    have hit := forced a base (fun l hl => all l (List.mem_append_left _ hl))
    have miss := (row_false_iff r a).mpr (fun l hl => all l (List.mem_append_right _ hl))
    rw [miss] at hit
    cases hit
  · rintro (forced | ⟨l,member,forced⟩) a model known
    · exact forced a model (fun _ h => (List.not_mem_nil h).elim)
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,member,forced a model known⟩

def baseCovers (p : GuardImplicationTable.Oracle × Clause Nat) : Bool :=
  if p.2.length ≤ 2 then clauseCheck p.1 p.2 else UnitConsequences.rejects (p.1,p.2.map opposite)

theorem base_covers_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (r : Clause Nat) :
    baseCovers (GuardImplicationTable.build f,r) = true ↔ ForcesRow f [] r := by
  by_cases short : r.length ≤ 2
  · rw [baseCovers,ite_eq_left short,clauseCheck_exact width r short]
    simp [ForcesRow,Holds]
  · rw [baseCovers,ite_eq_right short,UnitConsequences.rejects_exact width,base_forces_iff]

abbrev Job := (GuardImplicationTable.Oracle × Clause Nat) × CNF Nat

def forcedLetters (p : Job) : Clause Nat :=
  p.2.flatten.dedup.filter (fun l => query (p.1.1,p.1.2,l))

theorem forced_letters_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {k : Clause Nat}
    (feasible : Feasible f k) (g : CNF Nat) (l : Literal Nat) :
    l ∈ forcedLetters ((GuardImplicationTable.build f,k),g) ↔ l ∈ g.flatten ∧ Forces f k l := by
  simp only [forcedLetters,List.mem_filter,List.mem_dedup,query_exact width feasible]

def trim (p : Job) : CNF Nat :=
  let force := forcedLetters p
  p.2.filter (fun r => !(baseCovers (p.1.1,r) || r.any force.contains))

theorem trim_sublist (p : Job) : (trim p).Sublist p.2 := List.filter_sublist

theorem removed_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {k : Clause Nat}
    (feasible : Feasible f k) {g : CNF Nat} {r : Clause Nat} (used : r ∈ g) :
    r ∉ trim ((GuardImplicationTable.build f,k),g) ↔ ForcesRow f k r := by
  rw [contextual_row_iff width feasible]
  simp only [trim,List.mem_filter,used,true_and,Bool.not_eq_true',Bool.not_eq_false,Bool.or_eq_true,
    base_covers_exact width,List.any_eq_true,List.contains_iff_mem,forced_letters_exact width feasible]
  exact or_congr Iff.rfl (exists_congr fun l => and_congr_right fun seen =>
    and_iff_right (List.mem_flatten.mpr ⟨r,used,seen⟩))

theorem trim_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (k : Clause Nat) (g : CNF Nat) {a : Nat → Bool} (base : f.eval a = true) (known : Holds k a) :
    (trim ((GuardImplicationTable.build f,k),g)).eval a = g.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro held r used
    by_cases inside : r ∈ trim ((GuardImplicationTable.build f,k),g)
    · exact held r inside
    · exact (removed_exact width ⟨a,base,known⟩ used).mp inside a base known
  · intro held r used
    exact held r ((trim_sublist _).subset used)

theorem combined_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (k : Clause Nat) (g : CNF Nat) (a : Nat → Bool) :
    (f ++ units k ++ trim ((GuardImplicationTable.build f,k),g)).eval a =
      (f ++ units k ++ g).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_append,Bool.and_eq_true,units_exact]
  refine and_congr_right fun both => ?_
  rw [trim_exact width k g both.1 both.2]

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := GuardImplicationTable.encOracle
private abbrev A := encPair Q R
private abbrev J := encPair A C

private theorem opposite_poly : ComputableInPolyTime (opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem base_covers_poly : ComputableInPolyTime baseCovers A B := by
  let row := snd Q R
  let table := fst Q R
  have short := unary_le' ((length_list L).comp row) (const 2)
  have wider := UnitConsequences.rejects_poly.comp (table.prod ((map opposite_poly).comp row))
  exact (short.ite clauseCheck_poly wider).of_enc_eq (fun p => by
    by_cases short : p.2.length ≤ 2 <;> simp [baseCovers,short])

theorem forced_letters_poly : ComputableInPolyTime forcedLetters J R := by
  let input := fst J L
  let l := snd J L
  have letters := (AutarkyProfile.dedup_poly L).comp ((flatten L).comp (snd A C))
  exact filterWithInput (test := fun (p : Job) l => query (p.1.1,p.1.2,l)) letters
    (UnitConsequences.query_poly.comp (input.fst'.fst'.prod (input.fst'.snd'.prod l)))

attribute [local irreducible] baseCovers forcedLetters in
theorem trim_poly : ComputableInPolyTime trim J C := by
  let Z := encPair J R
  let input := fst Z R
  let row := snd Z R
  let q := encPair Z R
  have base := base_covers_poly.comp (input.fst'.fst'.fst'.prod row)
  have already := anyWithInput (test := fun (p : (Job × Clause Nat) × Clause Nat) l => p.1.2.contains l)
    row (contains (fst q L).fst'.snd' (snd q L))
  have keep := bool_not.comp (bool_or' base already)
  have filtered := filterWithInput (test := fun (p : Job × Clause Nat) r =>
    !(baseCovers (p.1.1.1,r) || r.any p.2.contains)) (fst J R).snd' keep
  exact (filtered.comp (id'.prod forced_letters_poly)).of_enc_eq (fun _ => rfl)

end Native

private def exampleChain : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)]]
private def candidates : CNF Nat :=
  [[(2,true),(4,true),(5,true)],[(0,false),(2,true),(3,true)],[(2,false),(4,true),(5,true)]]

theorem strict_trim_changes_with_context :
    let o := GuardImplicationTable.build exampleChain
    let p : Clause Nat := [(0,true)]
    let q : Clause Nat := [(0,false)]
    forcedLetters ((o,p),candidates) = [(2,true)] ∧
    forcedLetters ((o,q),candidates) = [(0,false)] ∧
    trim ((o,p),candidates) = [[(2,false),(4,true),(5,true)]] ∧
    trim ((o,q),candidates) = [[(2,true),(4,true),(5,true)],[(2,false),(4,true),(5,true)]] ∧
    baseCovers (o,[(0,false),(2,true),(3,true)]) = true := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.ImpliedRows
