import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientBoardNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutReduction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.HardImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form encForm complement_source)
open SignedPropagationSubstitution (signedValue tautology)
open CommonQuotient (rows rows_eval lookup)

set_option maxHeartbeats 1000000

def relative (q : Query) : State := (rows q.2.1 q.2.2 true,q.1)

def falseQuery : Query := ([(0,1,1)],0,1)

def seed (q : Query) : State :=
  if q.2.1 = q.2.2 then relative falseQuery else relative q

def image (q : Query) : CNF Nat := reduce (seed q)

theorem relative_exact (q : Query) : Sat (relative q) ↔ Pinned q := by
  constructor
  · rintro ⟨a,board,body⟩
    have opposite := (rows_eval a q.2.1 q.2.2 true).mp board
    cases hx : a q.2.1 <;> cases hy : a q.2.2 <;> simp [signedValue,hx,hy] at opposite
    · exact ⟨fun v => !a v,complement_source body,by simp [hx],by simp [hy]⟩
    · exact ⟨a,body,hx,hy⟩
  · rintro ⟨a,body,hx,hy⟩
    exact ⟨a,(rows_eval a q.2.1 q.2.2 true).mpr (by simp [signedValue,hx,hy]),body⟩

private theorem false_query : ¬ Pinned falseQuery := by
  rintro ⟨a,body,hx,hy⟩
  have hit : a 0 = a 1 ∨ a 0 = a 1 := body (0,1,1) (by decide)
  change a 0 = true at hx
  change a 1 = false at hy
  simp [hx,hy] at hit

theorem seed_exact (q : Query) : Sat (seed q) ↔ Pinned q := by
  by_cases same : q.2.1 = q.2.2
  · rw [seed,ite_eq_left same,relative_exact]
    exact ⟨fun h => (false_query h).elim, fun ⟨a,_,hi,lo⟩ => by rw [same,lo] at hi; contradiction⟩
  · rw [seed,ite_eq_right same,relative_exact]

private theorem relative_width (q : Query) : Width (relative q) := by
  intro r used
  change r ∈ rows q.2.1 q.2.2 true at used
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact le_rfl

private theorem relative_free {q : Query} (apart : q.2.1 ≠ q.2.2) : BasisCovers.Free (relative q).1 := by
  intro l
  let y := q.2.2
  by_cases port : l.1 = y
  · let a : Nat → Bool := fun x => if x = y then l.2 else !l.2
    exact ⟨a,(rows_eval a ..).mpr (by simp [a,y,apart,signedValue]),by simp [a,port]⟩
  · let a : Nat → Bool := fun x => if x = y then !l.2 else l.2
    exact ⟨a,(rows_eval a ..).mpr (by simp [a,y,apart,signedValue]),by simp [a,port]⟩

private theorem name_key {s : State} {x : Nat} (seen : x ∈ s.1.vars) : x ∈ Projected.keys s :=
  List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr seen))

theorem relative_board_empty (q : Query) (apart : q.2.1 ≠ q.2.2) :
    Board.normalized (relative q) = [] := by
  let s := relative q
  let x := q.2.1
  let y := q.2.2
  let p := buildPlan s
  have source : ([(x,false),(y,false)] : Row) ∈ s.1 := by
    change _ ∈ rows x y true
    simp [rows]
  have keyX : x ∈ Projected.keys s := name_key (CNF.mem_vars.mpr ⟨_,source,false,by simp⟩)
  have keyY : y ∈ Projected.keys s := name_key (CNF.mem_vars.mpr ⟨_,source,false,by simp⟩)
  have link : Related s.1 x y := ⟨true,fun a valid => (rows_eval a x y true).mp valid⟩
  have width := relative_width q
  have sameName : (lookup p x).1 = (lookup p y).1 := (class_exact width keyX keyY).mpr link
  let a : Nat → Bool := fun n => n == x
  have high : a x = true := by simp [a]
  have low : a y = false := by simp [a,x,y,Ne.symm apart]
  have valid : s.1.eval a = true := (rows_eval a x y true).mpr (by simp [signedValue,high,low])
  have bits : (lookup p x).2 ≠ (lookup p y).2 := by
    intro eq
    have pos := board_restores width valid keyX
    have neg := board_restores width valid keyY
    change a x = signedValue (a (lookup p x).1) (lookup p x).2 at pos
    change a y = signedValue (a (lookup p y).1) (lookup p y).2 at neg
    rw [sameName,eq] at pos
    have boom := pos.trans neg.symm
    simp [high,low] at boom
  change contract p (rows x y true) = []
  rcases fstEq : lookup p x with ⟨i,e⟩
  rcases sndEq : lookup p y with ⟨j,d⟩
  rw [fstEq,sndEq] at sameName bits
  change i = j at sameName
  subst j
  cases e <;> cases d <;>
    simp_all [contract,rows,HornPair.clean,SignedPropagationSubstitution.rewrite,
      SignedPropagationSubstitution.rename,tautology,signedValue,PropagationRepair.opposite]

theorem seed_shape (q : Query) : Width (seed q) ∧ BasisCovers.Free (seed q).1 ∧
    Board.normalized (seed q) = [] := by
  have claim (r : Query) (different : r.2.1 ≠ r.2.2) :=
    And.intro (relative_width r) (And.intro (relative_free different) (relative_board_empty r different))
  by_cases same : q.2.1 = q.2.2
  · rw [seed,ite_eq_left same]
    exact claim falseQuery (by decide)
  · rw [seed,ite_eq_right same]
    exact claim q same

theorem image_exact (q : Query) : (image q).Satisfiable ↔ Pinned q :=
  (reduce_sat (seed_shape q).1).trans (seed_exact q)

theorem image_only_rows (q : Query) :
    image q = contract (buildPlan (seed q)) ((seed q).2.flatMap Anchors.rowCNF) := by
  have split (p : CommonQuotient.Plan) (f g : CNF Nat) :
      contract p (f ++ g) = contract p f ++ contract p g := by
    simp only [contract,SignedPropagationSubstitution.rewrite,HornPair.clean,List.map_append,List.filter_append]
  unfold image reduce formula
  rw [split]
  change Board.normalized (seed q) ++ _ = _
  rw [(seed_shape q).2.2]
  rfl

theorem image_width (q : Query) : ∀ c ∈ image q,c.length ≤ 3 := by
  intro c used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨src,hSrc,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map]
  rcases List.mem_append.mp hSrc with b | body
  · exact ((seed_shape q).1 _ b).trans (by decide)
  · obtain ⟨t,_,row⟩ := List.mem_flatMap.mp body
    simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl <;> exact le_rfl

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev E := encPair N N
private abbrev Q := encQuery
private abbrev S := UnitGround.encState

private theorem frame_poly :
    ComputableInPolyTime (fun p : Nat × Nat => rows p.1 p.2 true) E encCNF := by
  let x := fst N N
  let y := snd N N
  have clause (b : Bool) : ComputableInPolyTime (fun p : Nat × Nat => [(p.1,b),(p.2,b)]) E R :=
    cons' (x.prod (const (encOut := B) b)) (cons' (y.prod (const (encOut := B) b)) (const []))
  exact cons' (clause false) (cons' (clause true) (const ([] : CNF Nat)))

theorem seed_poly : ComputableInPolyTime seed Q S := by
  let pins := snd encForm E
  have normal := (frame_poly.comp pins).prod (fst encForm E)
  exact ((beq pins.fst' pins.snd').ite (const (encOut := S) (relative falseQuery)) normal).of_enc_eq
    (fun q => by by_cases equal : q.2.1 = q.2.2 <;> simp [seed,relative,equal])

theorem image_poly : ComputableInPolyTime image Q encCNF := reduce_poly.comp seed_poly

def IsImage (f : CNF Nat) : Prop := ∃ q,image q = f

def ImageProblem : Set (CNF Nat) := {f | IsImage f ∧ f.Satisfiable}

theorem image_reduction : PolyTimeReducible Q encCNF PinnedProblem ImageProblem :=
  ⟨image,image_poly,fun q => by
    change Pinned q ↔ IsImage (image q) ∧ (image q).Satisfiable
    exact (image_exact q).symm.trans (and_iff_right ⟨q,rfl⟩).symm⟩

theorem image_npHard : NPHard encCNF ImageProblem := pinned_npHard.trans image_reduction

theorem P_eq_NP_of_image_solver (solve : CNF Nat → Bool) (native : ComputableInPolyTime solve encCNF B)
    (correct : ∀ f, IsImage f → (solve f = true ↔ f.Satisfiable)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_pinned_solver (solve ∘ image) (native.comp image_poly)
    (fun q => (correct _ ⟨q,rfl⟩).trans (image_exact q)) enc

namespace Controls

set_option maxRecDepth 4096

def negative : Query := ([(0,2,3),(1,2,3),(2,0,3),(2,1,3)],0,1)
def positive : Query := ([(0,2,3),(1,2,3),(2,0,3),(1,2,3)],0,1)

theorem same_support :
    (seed negative).1 = (seed positive).1 ∧
      (negative.1.map fun r => (Pivot.rowNames r).toFinset) =
        (positive.1.map fun r => (Pivot.rowNames r).toFinset) := by decide +kernel

theorem genuine_ternary :
    (∀ c ∈ image negative,c.length = 3) ∧ (∀ c ∈ image positive,c.length = 3) ∧
      decide (seed negative) = none ∧ decide (seed positive) = none := by decide +kernel

private theorem unsat : ¬ Pinned negative := by
  rintro ⟨a,body,hi,lo⟩
  change a 0 = true at hi
  change a 1 = false at lo
  have at0 : a 0 = a 2 ∨ a 0 = a 3 := body (0,2,3) (by decide)
  have at1 : a 1 = a 2 ∨ a 1 = a 3 := body (1,2,3) (by decide)
  have at2 : a 2 = a 0 ∨ a 2 = a 3 := body (2,0,3) (by decide)
  have at3 : a 2 = a 1 ∨ a 2 = a 3 := body (2,1,3) (by decide)
  cases h₂ : a 2 <;> cases h₃ : a 3 <;> simp_all

private theorem sat : Pinned positive := by
  let a : Nat → Bool := fun n => (n == 0) || (n == 2)
  exact ⟨a,by
    change ∀ t ∈ positive.1, a t.1 = a t.2.1 ∨ a t.1 = a t.2.2
    decide +kernel,rfl,rfl⟩

theorem opposite_after_normalization :
    ¬ (image negative).Satisfiable ∧ (image positive).Satisfiable :=
  ⟨fun h => unsat ((image_exact _).mp h),(image_exact _).mpr sat⟩

end Controls

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.HardImage
