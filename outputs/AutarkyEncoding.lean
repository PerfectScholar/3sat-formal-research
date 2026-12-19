import AutarkySaturation
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! The existence test separates supports from the two incompatible signs. -/
namespace AutarkyWidth

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM
open ComputableInPolyTime

def rail (l : Literal Nat) : Nat := if l.2 then original l.1 else complement l.1

theorem rail_injective : Function.Injective rail := by
  rintro ⟨v, s⟩ ⟨w, t⟩ equal
  cases s <;> cases t <;> simp [rail, original, complement] at equal ⊢ <;> omega

private def positive (l : Literal Nat) : Literal Nat := (rail l, true)
private def hit (c : Clause Nat) : Clause Nat := c.map positive

private def signedNames (v : Nat) : Clause Nat := [(v, true), (v, false)]
private def top (f : CNF Nat) : Clause Nat := hit (f.distinctVars.flatMap signedNames)

private def exclusion (v : Nat) : Clause Nat := [(original v, false), (complement v, false)]
private def demand (c : Clause Nat) (l : Literal Nat) : Clause Nat := (rail l, false) :: hit c
private def obligations (c : Clause Nat) : CNF Nat :=
  c.flatMap fun l => [demand c (l.1, true), demand c (l.1, false)]

def encodeAutarky (f : CNF Nat) : CNF Nat :=
  top f :: (f.distinctVars.map exclusion ++ f.flatMap obligations)

/-- The nonemptiness row and touched-clause obligations, before sign exclusions. -/
def relaxedAutarky (f : CNF Nat) : CNF Nat := top f :: f.flatMap obligations

private theorem hit_has_no_negative (c : Clause Nat) : (hit c).filter (fun l => !l.2) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro l present negative
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp present
  simp [positive] at negative

/-- The only clauses outside dual-Horn are the consistency pairs. -/
theorem encodeAutarky_clause_shape (f : CNF Nat) {d : Clause Nat} (present : d ∈ encodeAutarky f) :
    (d.filter (fun l => !l.2)).length ≤ 1 ∨
    ∃ v ∈ f.vars, d = [(original v, false), (complement v, false)] := by
  rcases List.mem_cons.mp present with first | rest
  · subst d
    exact Or.inl (by simp [top, hit_has_no_negative])
  · rcases List.mem_append.mp rest with conflicts | checks
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp conflicts
      exact Or.inr ⟨v, CNF.mem_distinctVars.mp hv, rfl⟩
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp checks
      obtain ⟨l, _, rule⟩ := List.mem_flatMap.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rule
      rcases rule with rfl | rfl <;> exact Or.inl (by simp [demand, hit_has_no_negative])

theorem consistency_pairs_disjoint {v w : Nat} (different : v ≠ w) :
    Disjoint ({original v, complement v} : Finset Nat) {original w, complement w} := by
  apply Finset.disjoint_left.mpr
  intro x inV inW
  simp only [Finset.mem_insert, Finset.mem_singleton, original, complement] at inV inW
  omega

private theorem hit_eval (a : Nat → Bool) (c : Clause Nat) :
    (hit c).eval a = true ↔ ∃ l ∈ c, a (rail l) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, present, good⟩
    obtain ⟨w, seen, rfl⟩ := List.mem_map.mp present
    exact ⟨w, seen, good⟩
  · rintro ⟨w, seen, good⟩
    exact ⟨positive w, List.mem_map.mpr ⟨w, seen, rfl⟩, good⟩

private theorem top_eval (a : Nat → Bool) (f : CNF Nat) :
    (top f).eval a = true ↔ ∃ v ∈ f.vars, ∃ s : Bool, a (rail (v, s)) = true := by
  rw [top, hit_eval]
  constructor
  · rintro ⟨l, present, good⟩
    obtain ⟨v, used, rows⟩ := List.mem_flatMap.mp present
    simp only [signedNames, List.mem_cons, List.not_mem_nil, or_false] at rows
    rcases rows with rfl | rfl
    · exact ⟨v, CNF.mem_distinctVars.mp used, true, good⟩
    · exact ⟨v, CNF.mem_distinctVars.mp used, false, good⟩
  · rintro ⟨v, present, sign, good⟩
    refine ⟨(v, sign), List.mem_flatMap.mpr ⟨v, CNF.mem_distinctVars.mpr present, ?_⟩, good⟩
    cases sign <;> simp [signedNames]

private theorem exclusion_eval (a : Nat → Bool) (v : Nat) :
    (exclusion v).eval a = true ↔ ¬ (a (original v) = true ∧ a (complement v) = true) := by
  cases h : a (original v) <;> cases g : a (complement v) <;>
    simp [exclusion, Clause.eval_cons, Literal.eval, h, g]

private theorem demand_eval (a : Nat → Bool) (c : Clause Nat) (l : Literal Nat) :
    (demand c l).eval a = true ↔ (a (rail l) = true → ∃ w ∈ c, a (rail w) = true) := by
  cases h : a (rail l) <;> simp [demand, Clause.eval_cons, Literal.eval, h, hit_eval]

private theorem obligations_eval (a : Nat → Bool) (c : Clause Nat) :
    CNF.eval a (obligations c) = true ↔
      ∀ l ∈ c, ∀ s : Bool, a (rail (l.1, s)) = true → ∃ w ∈ c, a (rail w) = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h l present s
    apply (demand_eval a c (l.1, s)).mp
    apply h
    apply List.mem_flatMap.mpr
    refine ⟨l, present, ?_⟩
    cases s <;> simp
  · intro h d hd
    obtain ⟨l, present, rule⟩ := List.mem_flatMap.mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at rule
    rcases rule with rfl | rfl
    · exact (demand_eval _ _ _).mpr (h l present true)
    · exact (demand_eval _ _ _).mpr (h l present false)

theorem encoded_eval (f : CNF Nat) (a : Nat → Bool) :
    (encodeAutarky f).eval a = true ↔
      (∃ v ∈ f.vars, ∃ s : Bool, a (rail (v, s)) = true) ∧
      (∀ v ∈ f.vars, ¬(a (original v) = true ∧ a (complement v) = true)) ∧
      (∀ c ∈ f, ∀ l ∈ c, ∀ s : Bool, a (rail (l.1, s)) = true → ∃ w ∈ c, a (rail w) = true) := by
  simp only [encodeAutarky, CNF.eval_cons, CNF.eval_append, Bool.and_eq_true, top_eval,
    CNF.eval_map_eq_true_iff, CNF.mem_distinctVars, exclusion_eval]
  have rows : CNF.eval a (f.flatMap obligations) = true ↔
      ∀ c ∈ f, CNF.eval a (obligations c) = true := by
    simp only [CNF.eval_eq_true_iff]
    constructor
    · intro h c hc d hd
      exact h d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
    · intro h d hd
      obtain ⟨c, hc, nested⟩ := List.mem_flatMap.mp hd
      exact h c hc d nested
  simp only [rows, obligations_eval]

/-- Positive autarkies of the relaxation are exactly the sets of selected signs
    in which every touched clause has a selected satisfying literal. -/
theorem relaxed_safe_iff (f : CNF Nat) (selected : Finset Nat) :
    Autarky (relaxedAutarky f) selected (fun _ => true) ↔
      ∀ c ∈ f, ∀ l ∈ c, ∀ s : Bool, rail (l.1, s) ∈ selected → ∃ w ∈ c, rail w ∈ selected := by
  constructor
  · intro safe c hc l hl s used
    have rule : demand c (l.1, s) ∈ obligations c := by
      apply List.mem_flatMap.mpr
      exact ⟨l, hl, by cases s <;> simp⟩
    have row : demand c (l.1, s) ∈ relaxedAutarky f :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, rule⟩)
    obtain ⟨hitLit, present, inside, sign⟩ := safe _ row ⟨(rail (l.1, s), false), by simp [demand], used⟩
    rcases List.mem_cons.mp present with hitHead | hitTail
    · rw [hitHead] at sign
      contradiction
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hitTail
      exact ⟨w, hw, inside⟩
  · intro needed d present touched
    rcases List.mem_cons.mp present with first | rest
    · subst d
      obtain ⟨l, hl, hlIn⟩ := touched
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
      exact ⟨positive w, List.mem_map.mpr ⟨w, hw, rfl⟩, hlIn, rfl⟩
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp rest
      obtain ⟨l, hl, casesRule⟩ := List.mem_flatMap.mp h
      have satisfies (s : Bool) (touch : ∃ lit ∈ demand c (l.1, s), lit.1 ∈ selected) :
          ∃ lit ∈ demand c (l.1, s), lit.1 ∈ selected ∧ true = lit.2 := by
        obtain ⟨lit, hLit, inside⟩ := touch
        rcases List.mem_cons.mp hLit with head | tail
        · rw [head] at inside
          obtain ⟨w, hw, selectedW⟩ := needed c hc l hl s inside
          exact ⟨positive w, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩), selectedW, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp tail
          exact ⟨positive w, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩), inside, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at casesRule
      rcases casesRule with rfl | rfl
      · exact satisfies true touched
      · exact satisfies false touched

theorem encodeAutarky_correct (f : CNF Nat) : (encodeAutarky f).Satisfiable ↔ NonemptyAutarky f := by
  constructor
  · rintro ⟨a, model⟩
    obtain ⟨⟨v, used, s, picked⟩, consistent, require⟩ := (encoded_eval f a).mp model
    let selected (v : Nat) := a (original v) = true ∨ a (complement v) = true
    let assigned := f.vars.toFinset.filter selected
    have mark (l : Literal Nat) (occurs : l.1 ∈ f.vars) (set : a (rail l) = true) :
        l.1 ∈ assigned ∧ a (original l.1) = l.2 := by
      rcases l with ⟨w, b⟩
      cases b
      · have neg : a (complement w) = true := set
        refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs, Or.inr neg⟩, ?_⟩
        cases h : a (original w)
        · rfl
        · exact (consistent w occurs ⟨h, neg⟩).elim
      · have pos : a (original w) = true := set
        exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs, Or.inl pos⟩, pos⟩
    refine ⟨assigned, fun w => a (original w), fun _ h => (Finset.mem_filter.mp h).1,
      ⟨v, (mark (v, s) used picked).1⟩, ?_⟩
    intro c hc touched
    obtain ⟨l, hl, inside⟩ := touched
    have choice := (Finset.mem_filter.mp inside).2
    obtain ⟨w, hw, good⟩ : ∃ w ∈ c, a (rail w) = true := by
      rcases choice with pos | neg
      · exact require c hc l hl true pos
      · exact require c hc l hl false neg
    have occurs := CNF.mem_vars.mpr ⟨c, hc, w.2, hw⟩
    exact ⟨w, hw, (mark w occurs good).1, (mark w occurs good).2⟩
  · rintro ⟨assigned, value, subset, nonempty, safe⟩
    classical
    let bits (l : Literal Nat) : Bool := decide (l.1 ∈ assigned) && (value l.1 == l.2)
    let a := Function.extend rail bits (fun _ => false)
    have same : a ∘ rail = bits := Function.extend_comp rail_injective _ _
    have marks (l : Literal Nat) : a (rail l) = true ↔ l.1 ∈ assigned ∧ value l.1 = l.2 := by
      have h := congrFun same l
      change a (rail l) = bits l at h
      simp [h, bits]
    refine ⟨a, (encoded_eval f a).mpr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨v, hv⟩ := nonempty
      exact ⟨v, List.mem_toFinset.mp (subset hv), value v, (marks (v, value v)).mpr ⟨hv, rfl⟩⟩
    · intro v _ both
      have pos : value v = true := ((marks (v, true)).mp both.1).2
      have neg : value v = false := ((marks (v, false)).mp both.2).2
      simp [pos] at neg
    · intro c hc l hl sign used
      have member : l.1 ∈ assigned := ((marks (l.1, sign)).mp used).1
      obtain ⟨w, hw, picked, agrees⟩ := safe c hc ⟨l, hl, member⟩
      exact ⟨w, hw, (marks w).mpr ⟨picked, agrees⟩⟩

private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit

theorem rail_poly : ComputableInPolyTime rail encLit encNat := by
  have name := fst encNat encBool
  exact (snd encNat encBool).ite (original_poly.comp name) (complement_poly.comp name)

private theorem hit_poly : ComputableInPolyTime hit encCl encCl :=
  map (rail_poly.prod (const true))

private theorem names_poly : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars) encCNF (encList encNat) :=
  CNF.computableInPolyTime_distinctVars encNat

private theorem signedNames_poly : ComputableInPolyTime signedNames encNat encCl := by
  unfold signedNames
  fun_prop

private theorem top_poly : ComputableInPolyTime top encCNF encCl := by
  have program := hit_poly.comp ((flatten encLit).comp ((map signedNames_poly).comp names_poly))
  exact program.of_enc_eq (fun f => by simp [top, List.flatten_eq_flatMap, List.flatMap_map])

private theorem exclusion_poly : ComputableInPolyTime exclusion encNat encCl := by
  exact cons' (original_poly.prod (const false)) (cons' (complement_poly.prod (const false)) (const []))

private theorem obligations_poly : ComputableInPolyTime obligations encCl encCNF := by
  have row := fst encCl encLit
  have name := (snd encCl encLit).fst'
  have rule (s : Bool) : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => demand p.1 (p.2.1, s))
      (encPair encCl encLit) encCl := by
    have marked := rail_poly.comp (name.prod (const s))
    exact cons' (marked.prod (const false)) (hit_poly.comp row)
  have one : ComputableInPolyTime
      (fun p : Clause Nat × Literal Nat => [demand p.1 (p.2.1, true), demand p.1 (p.2.1, false)])
      (encPair encCl encLit) (encList encCl) := cons' (rule true) (cons' (rule false) (const []))
  exact flatMapWithInput id' one

theorem encodeAutarky_poly : ComputableInPolyTime encodeAutarky encCNF encCNF := by
  have conflicts := (map exclusion_poly).comp names_poly
  have checks : ComputableInPolyTime (fun f : CNF Nat => f.flatMap obligations) encCNF (encList encCl) := by
    have program := (flatten encCl).comp ((map obligations_poly).comp (id' (encIn := encCNF)))
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using program
  exact cons' top_poly (listAppend' conflicts checks)

private def widthCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

private def encodeThreeAutarky (f : CNF Nat) : CNF Nat :=
  if widthCheck f then encodeAutarky f else [[]]

private theorem encodeThreeAutarky_poly : ComputableInPolyTime encodeThreeAutarky encCNF encCNF := by
  have check : ComputableInPolyTime widthCheck encCNF encBool := by
    unfold widthCheck
    fun_prop
  exact check.ite encodeAutarky_poly (const [[]])

private theorem reduceThreeAutarky : PolyTimeReducible encCNF encCNF ThreeAutarky SAT := by
  refine ⟨encodeThreeAutarky, encodeThreeAutarky_poly, fun f => ?_⟩
  have width : widthCheck f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by simp [widthCheck, List.all_eq_true]
  change ((∀ c ∈ f, c.length ≤ 3) ∧ NonemptyAutarky f) ↔ (encodeThreeAutarky f).Satisfiable
  rw [← width]
  by_cases h : widthCheck f = true
  · simpa [encodeThreeAutarky, h] using (encodeAutarky_correct f).symm
  · simp [encodeThreeAutarky, h, CNF.Satisfiable, CNF.eval_cons]

theorem threeAutarky_mem_NP : ThreeAutarky ∈ NP encCNF :=
  reduceThreeAutarky.mem_NP CookLevin.SAT_npComplete.1

theorem threeAutarky_npComplete : NPComplete encCNF ThreeAutarky :=
  ⟨threeAutarky_mem_NP, threeAutarky_npHard⟩

end AutarkyWidth

#print axioms AutarkyWidth.encodeAutarky_correct
#print axioms AutarkyWidth.encodeAutarky_clause_shape
#print axioms AutarkyWidth.threeAutarky_npComplete
