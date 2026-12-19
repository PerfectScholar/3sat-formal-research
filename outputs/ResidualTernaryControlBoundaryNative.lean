import ResidualTernaryControlBoundary

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encList encNat
private abbrev B := encBool
private abbrev Q := encPair (encPair F encBlock) V
private abbrev T := encPair Q encState
private abbrev O := encOption B

private theorem names_poly : ComputableInPolyTime names encBlock V :=
  (CNF.computableInPolyTime_distinctVars encNat).comp (listAppend' (fst F F) (snd F F))

theorem bankNames_poly : ComputableInPolyTime bankNames encBank V :=
  flatMapWithInput id' (names_poly.comp (snd encBank encBlock))

private theorem keep_poly : ComputableInPolyTime (fun p : Names × Clause Nat => keep p.1 p.2)
    (encPair V C) B := by
  let e := encPair V C
  exact allWithInput (snd V C) (contains (fst e L).fst' (snd e L).fst')

theorem split_poly : ComputableInPolyTime (fun p : CNF Nat × Names => split p.1 p.2)
    (encPair F V) (encPair F F) := by
  let e := encPair F V
  let good := keep_poly.comp ((fst e C).snd'.prod (snd e C))
  exact (filterWithInput (fst F V) (bool_not.comp good)).prod (filterWithInput (fst F V) good)

private theorem shared_poly : ComputableInPolyTime (fun p : (CNF Nat × Block) × Names => shared p.1 p.2) Q V := by
  let p := fst (encPair F encBlock) V
  let all := listAppend' (listAppend' p.fst' p.snd'.fst') p.snd'.snd'
  have values := (CNF.computableInPolyTime_distinctVars encNat).comp all
  exact filterWithInput values (contains (fst Q encNat).snd' (snd Q encNat))

theorem layout_poly : ComputableInPolyTime (fun p : State × Block => layout p.1 p.2)
    (encPair encState encBlock) T := by
  let e := encPair encState encBlock
  let s := fst encState encBlock
  let b := snd encState encBlock
  have rest := filterWithInput (test := fun (p : State × Block) d => d != p.2) s.snd'
    (bne (snd e encBlock) (fst e encBlock).snd')
  let live := bankNames_poly.comp rest
  let q := split_poly.comp (s.fst'.prod live)
  let pair := q.fst'.prod b
  exact (pair.prod (shared_poly.comp (pair.prod live))).prod (q.snd'.prod rest)

private theorem catalog_poly : ComputableInPolyTime (BinaryCoreSummary.catalog (V := Nat)) V F := by
  have signs : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) encNat C :=
    cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))
  let ls := flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)])
    (id' (encIn := V)) (signs.comp (snd V encNat))
  have units : ComputableInPolyTime (fun xs : Clause Nat => xs.map fun l => [l]) C F :=
    map (cons' (id' (encIn := L)) (const []))
  let e := encPair C L
  have rows : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.map fun l => [p.2,l]) e F :=
    mapWithInput (fst C L) (cons' (fst e L).snd' (cons' (snd e L) (const [])))
  let pairs := flatMapWithInput (f := fun (xs : Clause Nat) l => xs.map fun r => [l,r]) id' rows
  exact (cons' (const []) (listAppend' units pairs)).comp ls

theorem message_poly : ComputableInPolyTime message Q F := by
  let e := encPair F encBlock
  let q := fst e V
  let frame := q.fst'
  let b := q.snd'
  let phases' := cons' (listAppend' frame b.fst') (cons' (listAppend' frame b.snd') (const ([] : List (CNF Nat))))
  let common := JointPhaseHull.common_poly.comp ((phases'.comp (fst Q C)).prod (snd Q C))
  exact filterWithInput (catalog_poly.comp (snd e V)) common

private theorem thin_poly : ComputableInPolyTime thin T B :=
  unary_le' ((length_list encNat).comp (fst Q encState).snd') (const 2)

private theorem reduce_poly : ComputableInPolyTime reduce T encState := by
  let out := snd Q encState
  exact (listAppend' out.fst' (message_poly.comp (fst Q encState))).prod out.snd'

theorem pick_poly : ComputableInPolyTime pick encState (encOption encBlock) :=
  findWithInput (test := fun (s : State) b => thin (layout s b)) (snd F encBank) (thin_poly.comp layout_poly)

theorem step_poly : ComputableInPolyTime step encState encState :=
  optionElimWithInput (body := fun (s : State) b => reduce (layout s b)) pick_poly id' (reduce_poly.comp layout_poly)

theorem rounds_shape (s : State) (n : Nat) :
    let t := step^[n] s
    t.2.Sublist s.2 ∧ t.1.length ≤ s.1.length + 21*n ∧
      ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ bankNames s.2 := by
  induction n with
  | zero => exact ⟨List.Sublist.refl _,by simp,fun _ hr => Or.inl hr⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    let t := step^[n] s
    obtain ⟨sub,count,rows⟩ := ih
    change t.1.length ≤ s.1.length + 21*n at count
    change (step t).2.Sublist s.2 ∧ (step t).1.length ≤ s.1.length + 21*(n+1) ∧ _
    rcases step_cases t with stop | ⟨b,_,room,next⟩
    · rw [stop]
      exact ⟨sub,by omega,rows⟩
    · rw [next]
      refine ⟨(List.filter_sublist : (reduce (layout t b)).2.Sublist t.2).trans sub,?_,?_⟩
      · have first : (layout t b).2.1.length ≤ t.1.length := List.length_filter_le _ _
        have second := message_rows (layout t b).1 (of_decide_eq_true room)
        change ((layout t b).2.1 ++ message (layout t b).1).length ≤ _
        rw [List.length_append]
        omega
      · intro r hr
        rcases List.mem_append.mp hr with old | new
        · exact rows r (List.mem_filter.mp old).1
        · obtain ⟨wide,vars⟩ := message_spec new
          exact Or.inr ⟨wide,fun l hl => (sub.flatMap names).subset (layout_vars t b (vars l hl))⟩

private theorem name_bits {bs : List Block} {v : Nat} (h : v ∈ bankNames bs) :
    (encNat v).length ≤ (encBank bs).length := by
  obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp h
  have vars : v ∈ (b.1 ++ b.2).vars := CNF.mem_distinctVars.mp inside
  obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp vars
  have nat := length_le_encPair_left encNat encBool (v,d)
  have lit := length_le_encList_of_mem L hl
  have bounded : (encNat v).length ≤ (encBlock b).length := by
    rcases List.mem_append.mp hr with left | right
    · exact nat.trans (lit.trans ((length_le_encList_of_mem C left).trans (length_le_encPair_left F F b)))
    · exact nat.trans (lit.trans ((length_le_encList_of_mem C right).trans (length_le_encPair_right F F b)))
  exact bounded.trans (length_le_encList_of_mem encBlock hb)

private def storage (n : Nat) : Nat := 2 * ((22*n)*(16*n+21)) + 1 + n

private theorem storage_poly : PolyBounded (fun s : State => (encState s).length)
    (fun s => storage (encState s).length) := by
  let n : PolyBounded (fun s : State => (encState s).length) (fun s => (encState s).length) := .self
  let count := (PolyBounded.const 22).mul n
  let width := ((PolyBounded.const 16).mul n).add (.const 21)
  exact (((PolyBounded.const 2).mul (count.mul width)).add (.const 1)).add n

theorem state_encoding_bound {s t : State} {count : Nat} (sub : t.2.Sublist s.2)
    (rowCount : t.1.length ≤ count)
    (rows : ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ bankNames s.2) :
    (encState t).length ≤ 2*(count*(16*(encState s).length+21))+1+(encState s).length := by
  let n := (encState s).length
  have frameBits : (F s.1).length ≤ n := length_le_encPair_left F encBank s
  have bankBits : (encBank s.2).length ≤ n := length_le_encPair_right F encBank s
  have one (r : Clause Nat) (hr : r ∈ t.1) : (C r).length ≤ 8*n+10 := by
    rcases rows r hr with old | ⟨wide,inside⟩
    · have oldBits := (length_le_encList_of_mem C old).trans frameBits
      omega
    · have each (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2*n+2 := by
        have bits := (name_bits (inside l hl)).trans bankBits
        rcases l with ⟨v,d⟩
        change (encNat v).length ≤ n at bits
        simp only [L,BatchBinary.encLit,length_encPair]
        cases d <;> change 2*(encNat v).length+1+1 ≤ 2*n+2 <;> omega
      have bits := (length_encList_le L r each).trans (Nat.mul_le_mul_right (2*(2*n+2)+1) wide)
      change (C r).length ≤ _ at bits
      omega
  have first := (length_encList_le C t.1 one).trans (Nat.mul_le_mul_right (2*(8*n+10)+1) rowCount)
  rw [show 2*(8*n+10)+1 = 16*n+21 by omega] at first
  have last := (length_encList_sublist encBlock sub).trans bankBits
  rw [encState,length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 first) 1) last

theorem rounds_storage (s : State) (i : Nat) (within : i ≤ s.2.length) :
    (encState (step^[i] s)).length ≤ storage (encState s).length := by
  obtain ⟨sub,count,rows⟩ := rounds_shape s i
  have count₁ := (length_le_length_encList C s.1).trans (length_le_encPair_left F encBank s)
  have count₂ := within.trans ((length_le_length_encList encBlock s.2).trans (length_le_encPair_right F encBank s))
  change s.1.length ≤ (encState s).length at count₁
  change i ≤ (encState s).length at count₂
  exact state_encoding_bound sub (count.trans (show _ ≤ 22*(encState s).length by omega)) rows

theorem close_poly : ComputableInPolyTime close encState encState :=
  iterate ((length_list encBlock).comp (snd F encBank)) id' step_poly storage_poly rounds_storage

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) F O :=
  (finish_poly k).comp (close_poly.comp prepare_poly)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) F O := by
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (attempt_poly k)
    (Feedback.Pairwise.decideCNF_poly k) ((optionSome B).comp (snd F B))
  exact code.of_enc_eq fun f => by cases h : attempt k f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary
