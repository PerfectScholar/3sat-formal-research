import ResidualBinaryFrameRollingSolverNative

/-! Use ordinary clauses that can all be met by variables outside the affine board. -/
namespace CanonicalResidual.BinaryFrameMonomials.PrivateCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)
open PhaseJoin.AffineClauseVolume (Satisfiable)

def privateRow (used : List Nat) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => !used.contains l.1

def privateFrame (s : State) : CNF Nat := s.2.map (privateRow (XORSAT.labels s.1))

def accepts (f : CNF Nat) : Bool := f.all binary && TwoSAT.solve f

def solve (s : State) : Option Bool :=
  if accepts (privateFrame s) then some (XORSAT.solve s.1) else none

theorem accepts_exact (f : CNF Nat) :
    accepts f = true ↔ (∀ r ∈ f, r.length ≤ 2) ∧ f.Satisfiable := by
  unfold accepts
  rw [Bool.and_eq_true,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have width : f.all binary = true ↔ ∀ r ∈ f, r.length ≤ 2 := by
    simp [binary,List.all_eq_true]
  rw [width]
  tauto

theorem separate {s : State} (privateModel : (privateFrame s).Satisfiable) :
    Satisfiable s ↔ XORSAT.Satisfiable s.1 := by
  constructor
  · rintro ⟨a,affine,_⟩
    exact ⟨a,affine⟩
  · rintro ⟨a,affine⟩
    obtain ⟨b,ordinary⟩ := privateModel
    let used := XORSAT.labels s.1
    let merge : Nat → Bool := fun v => if used.contains v then a v else b v
    refine ⟨merge,?_,?_⟩
    · intro e he
      have same : e.vars.map merge = e.vars.map a := List.map_inj_left.mpr fun v hv => by
        have hit : used.contains v = true := List.contains_iff_mem.mpr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
        simp only [merge,ite_eq_left hit]
      simpa only [AffineEquation.Holds,same] using affine e he
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have listed : privateRow used r ∈ privateFrame s := List.mem_map_of_mem hr
      have hit := (CNF.eval_eq_true_iff ..).mp ordinary _ listed
      obtain ⟨l,hl,trueLit⟩ := (Clause.eval_eq_true_iff ..).mp hit
      have where_ := List.mem_filter.mp hl
      have absent : used.contains l.1 = false := by simpa using where_.2
      have agrees : merge l.1 = b l.1 := by simp only [merge,absent,Bool.false_eq_true,ite_false]
      apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨l,where_.1,by simpa only [Literal.eval,agrees] using trueLit⟩

theorem solve_exact {s : State} {b : Bool} (found : solve s = some b) : b = true ↔ Satisfiable s := by
  by_cases ok : accepts (privateFrame s) = true
  · have eq : XORSAT.solve s.1 = b := by simpa [solve,ok] using found
    exact (eq ▸ XORSAT.solve_eq_true_iff s.1).trans (separate ((accepts_exact _).mp ok).2).symm
  · simp [solve,ok] at found

private abbrev N := encNames
private abbrev G := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G encCNF
private abbrev O := encOption encBool

private theorem privateRow_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => privateRow p.1 p.2) (encPair N R) R := by
  let p := fst (encPair N R) L
  let l := snd (encPair N R) L
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) l => !p.1.contains l.1)
    (snd N R) (bool_not.comp (contains p.fst' l.fst'))

private theorem filterFrame_poly : ComputableInPolyTime
    (fun p : List Nat × CNF Nat => p.2.map (privateRow p.1)) (encPair N encCNF) encCNF := by
  let p := fst (encPair N encCNF) R
  let r := snd (encPair N encCNF) R
  exact mapWithInput (f := fun (p : List Nat × CNF Nat) r => privateRow p.1 r)
    (snd N encCNF) (privateRow_poly.comp (p.fst'.prod r))

theorem privateFrame_poly : ComputableInPolyTime privateFrame S encCNF :=
  filterFrame_poly.comp ((PhaseJoin.AffineRows.labels_poly.comp (fst G encCNF)).prod (snd G encCNF))

theorem accepts_poly : ComputableInPolyTime accepts encCNF encBool := by
  have narrow : ComputableInPolyTime (fun f : CNF Nat => f.all binary) encCNF encBool :=
    allWithInput (test := fun (_ : CNF Nat) r => binary r) id'
      (unary_le' ((length_list L).comp (snd encCNF R)) (const (encOut := encUnary) 2))
  exact bool_and' narrow TwoSAT.computableInPolyTime_solve

theorem solve_poly : ComputableInPolyTime solve S O := by
  have yes := (optionSome encBool).comp (XORSAT.computableInPolyTime_solve.comp (fst G encCNF))
  exact (accepts_poly.comp privateFrame_poly).ite yes (const (encOut := O) none)

def decideCNF (fallbackCap : Nat) (f : CNF Nat) : Option Bool :=
  match solve (AffineAbsorption.reduce (f,[])) with
  | some b => some b
  | none => Rolling.decideCNF fallbackCap f

theorem decideCNF_exact {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (found : decideCNF fallbackCap f = some b) : b = true ↔ f.Satisfiable := by
  cases next : solve (AffineAbsorption.reduce (f,[])) with
  | none => exact Rolling.decideCNF_exact (by simpa [decideCNF,next] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,next] using found
    subst b
    exact (solve_exact next).trans (by
      simpa [Satisfiable] using (AffineAbsorption.reduce_context (f,[]) [] (by
        intro v hv
        simp [CNF.mem_vars] at hv)))

theorem decideCNF_retains {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (old : Rolling.decideCNF fallbackCap f = some b) : decideCNF fallbackCap f = some b := by
  cases next : solve (AffineAbsorption.reduce (f,[])) with
  | none => simp [decideCNF,next,old]
  | some c =>
    have found : decideCNF fallbackCap f = some c := by simp [decideCNF,next]
    have same := (decideCNF_exact found).trans (Rolling.decideCNF_exact old).symm
    rw [found,Bool.eq_iff_iff.mpr same]

theorem decideCNF_poly (fallbackCap : Nat) : ComputableInPolyTime (decideCNF fallbackCap) encCNF O := by
  have state := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := N) []))
  have attempt := ComputableInPolyTime.comp (encIn := encCNF) (encMid := S) (encOut := O)
    solve_poly state
  have dispatch := optionElimWithInput (encC := O) (body := fun (_ : CNF Nat) b => some b)
    attempt (Rolling.decideCNF_poly fallbackCap) ((optionSome encBool).comp (snd encCNF encBool))
  exact dispatch.of_enc_eq
    (fun f => by cases answer : solve (AffineAbsorption.reduce (f,[])) <;> simp [decideCNF,answer])

end CanonicalResidual.BinaryFrameMonomials.PrivateCover
