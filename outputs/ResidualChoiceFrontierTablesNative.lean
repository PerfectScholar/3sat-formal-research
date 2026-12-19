import ResidualChoiceFrontierTables

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (shortWords mem_shortWords)

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev P := encPair T (encPair T N)
private abbrev Z := encPair N W
private abbrev O := encOption T
private abbrev A := encPair T N
private abbrev Instructions := encList A

theorem names_poly : ComputableInPolyTime names F N := by
  have emitted := flatMapWithInput (f := fun (_ : Network) (t : Table) => t.1) (id' (encIn := F))
    (snd F T).fst'
  exact (AutarkyProfile.dedup_poly encNat).comp emitted

private theorem scope_poly : ComputableInPolyTime scope P N := by
  let a := fst T (encPair T N)
  let b := snd T (encPair T N)
  exact (AutarkyProfile.dedup_poly encNat).comp (listAppend' a.fst' b.fst'.fst')

private theorem kept_poly : ComputableInPolyTime kept P N := by
  let rest := (fst P encNat).snd'.snd'
  exact filterWithInput (test := fun p : Step => p.2.2.contains) scope_poly (contains rest (snd P encNat))

theorem read_poly : ComputableInPolyTime (fun p : (List Nat × Word) × Nat => read p.1.1 p.1.2 p.2)
    (encPair Z encNat) V := by
  let I := encPair Z encNat
  let J := encPair encNat encUnary
  let offered := (zipIdx encNat).comp (fst Z encNat).fst'
  have found := findWithInput (test := fun (p : (List Nat × Word) × Nat) q => q.1 == p.2) offered
    (beq (snd I J).fst' (fst I J).snd')
  have answer := listGetDWithInput (fst I J).fst'.snd' (snd I J).snd' (none : Value)
  exact optionElimWithInput (body := fun (p : (List Nat × Word) × Nat) q => p.1.2.getD q.2 none)
    found (const none) answer

private theorem draw_poly :
    ComputableInPolyTime (fun p : (List Nat × Word) × List Nat => p.2.map (read p.1.1 p.1.2))
      (encPair Z N) W :=
  mapWithInput (f := fun (p : (List Nat × Word) × List Nat) v => read p.1.1 p.1.2 v)
    (snd Z N) (read_poly.comp ((fst (encPair Z N) encNat).fst'.prod (snd (encPair Z N) encNat)))

private theorem evalOn_poly :
    ComputableInPolyTime (fun p : Table × (List Nat × Word) => eval p.1 (read p.2.1 p.2.2))
      (encPair T Z) encBool :=
  contains (fst T Z).snd' (draw_poly.comp ((snd T Z).prod (fst T Z).fst'))

private theorem accepted_poly : ComputableInPolyTime (fun p : Step × Word => accepted p.1 p.2)
    (encPair P W) encBool := by
  let f := fst P W
  let env := (scope_poly.comp f).prod (snd P W)
  exact bool_and' (evalOn_poly.comp (f.fst'.prod env)) (evalOn_poly.comp (f.snd'.fst'.prod env))

private theorem samples_poly (cap : Nat) : ComputableInPolyTime (samples cap) N (encList W) := by
  have list := (ConsequenceClosure.shortWords_poly V cap).comp (const (encIn := N) palette)
  have same := beq ((length_list V).comp (snd N W)) ((length_list encNat).comp (fst N W))
  exact filterWithInput (test := fun (ns : List Nat) w => w.length == ns.length) list same

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) P T := by
  let p := fst P W
  let found := filterWithInput (test := accepted) ((samples_poly (cap+3)).comp scope_poly) accepted_poly
  have word := draw_poly.comp (((scope_poly.comp p).prod (snd P W)).prod (kept_poly.comp p))
  have words := mapWithInput (f := fun (p : Step) w => (kept p).map (read (scope p) w)) found word
  exact kept_poly.prod ((AutarkyProfile.dedup_poly W).comp words)

theorem step_poly (cap : Nat) : ComputableInPolyTime (step cap) P O := by
  have fits := unary_le' ((length_list encNat).comp scope_poly) (const (cap+3))
  have keep := unary_le' ((length_list encNat).comp kept_poly) (const cap)
  exact (bool_and' fits keep).ite ((optionSome T).comp (reduce_poly cap)) (const none)

theorem annotations_poly : ComputableInPolyTime annotations F Instructions := by
  let J := encPair T encUnary
  let src := fst F J
  let row := snd F J
  let suffix := listDropWithInput src (unary_add' row.snd' (const 1))
  exact mapWithInput (f := fun (ts : Network) p => (p.1,names (ts.drop (p.2+1))))
    (zipIdx T) (row.fst'.prod (names_poly.comp suffix))

private theorem advance_poly (cap : Nat) :
    ComputableInPolyTime (fun x : Option Table × (Table × List Nat) => advance cap x.1 x.2)
      (encPair O A) O := by
  let input := encPair O A
  have success := (step_poly cap).comp ((snd input T).prod (fst input T).snd')
  exact (optionElimWithInput (body := fun (p : Option Table × (Table × List Nat)) q => step cap (q,p.2))
    (fst O A) (const none) success).of_enc_eq (fun p => by rcases p with ⟨a,_⟩; cases a <;> rfl)

private theorem value_bits (v : Value) : (V v).length ≤ 3 := by
  cases v with
  | none => decide
  | some b => cases b <;> decide

private def wordBudget (cap : Nat) : Nat := (shortWords palette cap).length * (2*(7*cap)+1)

private def budget (cap bits : Nat) : Nat :=
  (O (some unit)).length + 2*(cap*(2*bits+1)) + wordBudget cap + 2

private theorem reduce_bits {cap : Nat} {p : Step} (fit : (kept p).length ≤ cap)
    {bits : Nat} (future : (N p.2.2).length ≤ bits) :
    (O (some (reduce cap p))).length ≤ budget cap bits := by
  have key (v : Nat) (hv : v ∈ kept p) : (encNat v).length ≤ bits :=
    (SizedListEncoding.length_elem_le (encA := encNat) (encL := N) _ _ (mem_kept.mp hv).2).trans future
  have header : (N (kept p)).length ≤ cap*(2*bits+1) :=
    (length_encList_le encNat _ key).trans (Nat.mul_le_mul_right _ fit)
  have valueRow (w : Word) (hw : w ∈ (reduce cap p).2) : (W w).length ≤ 7*cap := by
    have len := (mem_shortWords.mp (reduce_words fit hw)).1
    have bound := (length_encList_le V w (fun v _ => value_bits v)).trans (Nat.mul_le_mul_right _ len)
    simpa [Nat.mul_comm] using bound
  have data : (encList W (reduce cap p).2).length ≤ wordBudget cap :=
    (length_encList_le W _ valueRow).trans (Nat.mul_le_mul_right _ (reduce_row_count fit))
  simp only [encOption_some,List.length_cons,length_encPair,budget]
  change 2 * (N (kept p)).length + 1 + (encList W (reduce cap p).2).length + 1 ≤ _
  omega

private theorem advance_bits {cap : Nat} {p : Option Table × (Table × List Nat)} {bits : Nat}
    (future : (N p.2.2).length ≤ bits) : (O (advance cap p.1 p.2)).length ≤ budget cap bits := by
  obtain ⟨state,later⟩ := p
  cases state with
  | none => simp [advance,budget]
  | some front =>
    change (O (step cap (front,later))).length ≤ budget cap bits
    by_cases fits : permits cap (front,later) = true
    · rw [step,ite_eq_left fits]
      exact reduce_bits (of_decide_eq_true (Bool.and_eq_true_iff.mp fits).2) future
    · simp [step,fits,budget]

theorem collect_unit_poly (cap : Nat) :
    ComputableInPolyTime (collect cap unit) F O := by
  let size (s : Network) := budget cap (Instructions (annotations s)).length
  let inv (s : Network) (_ : List (Table × List Nat)) (state : Option Table) := (O state).length ≤ size s
  have clock : PolyBounded (fun s => (F s).length) size := by
    have n := annotations_poly.polyBounded_length
    unfold size budget
    exact (((PolyBounded.const (O (some unit)).length).add
      ((PolyBounded.const 2).mul ((PolyBounded.const cap).mul
        (((PolyBounded.const 2).mul n).add (PolyBounded.const 1))))).add
      (PolyBounded.const (wordBudget cap))).add (PolyBounded.const 2)
  have init (s : Network) : inv s [] (some unit) := by
    dsimp [inv,size,budget]
    omega
  have preserve (s : Network) (consumed : List (Table × List Nat)) (state : Option Table)
      (next : Table × List Nat) (taken : consumed ++ [next] <+: annotations s)
      (_old : inv s consumed state) : inv s (consumed ++ [next]) (advance cap state next) := by
    have present := taken.subset (List.mem_append_right _ List.mem_cons_self)
    have bound := SizedListEncoding.length_elem_le (encA := A) (encL := Instructions) _ _ present
    have header : (N next.2).length ≤ (Instructions (annotations s)).length := by
      change (A next).length ≤ _ at bound
      rw [length_encPair] at bound
      omega
    exact advance_bits (p := (state,next)) header
  exact (foldl_spec (step := advance cap) annotations_poly (const (some unit)) (advance_poly cap)
    inv init preserve clock (fun _ _ _ _ h => h)).1

theorem decideTables_poly (cap : Nat) : ComputableInPolyTime (decideTables cap) F (encOption encBool) := by
  let job := snd F T
  have word : ComputableInPolyTime (fun t : Table => t.1.map (fun _ => (none : Value))) T W :=
    (map (const (encIn := encNat) (encOut := V) (none : Value))).comp (fst N (encList W))
  have verdict : ComputableInPolyTime (fun t : Table => eval t (fun _ => none)) T encBool :=
    contains (snd N (encList W)) word
  exact optionMapWithInput (f := fun (_ : Network) t => eval t (fun _ => none))
    (collect_unit_poly cap) (verdict.comp job)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables
