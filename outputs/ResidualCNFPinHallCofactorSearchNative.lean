import ResidualCNFPinHallCofactorSearch

namespace CanonicalResidual.CNFPinHall.CofactorKeys

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2800000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Ns := encList N
private abbrev E := encPair Ns C
private abbrev G := encPair R R
private abbrev Gs := encList G
private abbrev BookEncoding := encPair C Gs
private abbrev K := encList U
private abbrev Ks := encList K
private abbrev W := encPair C Ks
private abbrev I := encPair R (encOption K)
private abbrev Is := encList I
private abbrev EE := encPair K (encPair B O)
private abbrev T := encList EE
private abbrev Q := encPair E (encPair C Is)

private theorem splitRow_poly : ComputableInPolyTime splitRow (encPair Ns R) G := by
  let input := encPair Ns R
  let rows := snd Ns R
  let has := contains (fst input L).fst' (snd input L).fst'
  have inside := filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) =>
    p.1.contains l.1) rows has
  have outside := filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) =>
    !p.1.contains l.1) rows (bool_not.comp has)
  exact inside.prod outside

theorem prepareBook_poly : ComputableInPolyTime prepareBook E BookEncoding := by
  let inside := fst E R
  let row := snd E R
  let split := mapWithInput (f := fun (p : Ready) r => splitRow (p.1,r)) (snd Ns C)
    (splitRow_poly.comp (inside.fst'.prod row))
  let listBodies := (AutarkyProfile.dedup_poly R).comp (map (snd R R))
  exact (listBodies.prod id').comp split

private theorem liveBody_poly : ComputableInPolyTime liveBody (encPair (encPair Gs R) R) B := by
  let A := encPair (encPair Gs R) R
  let source := fst A G
  let clause := snd A G
  let J := encPair A G
  let witness := snd J L
  let pins := (fst J L).fst'.fst'.snd'
  have taken := anyWithInput (test := fun (p : ((List Gate × Clause Nat) × Clause Nat) × Gate)
    (l : Literal Nat) => p.1.1.2.contains l) clause.fst' (contains pins witness)
  have keep := bool_and' (beq clause.snd' source.snd') (bool_not.comp taken)
  exact anyWithInput (test := fun (p : (List Gate × Clause Nat) × Clause Nat) g =>
    g.2 == p.2 && !(g.1.any p.1.2.contains)) (fst (encPair Gs R) R).fst' keep

theorem signature_poly : ComputableInPolyTime signature (encPair BookEncoding R) K := by
  let A := encPair BookEncoding R
  let J := encPair R U
  let input := fst A J
  let row := snd A J
  let test := liveBody_poly.comp ((input.fst'.snd'.prod input.snd').prod row.fst')
  let entries := (zipIdx R).comp (fst BookEncoding R).fst'
  let active := filterWithInput (test := fun (q : Book × Clause Nat) (r : Clause Nat × Nat) =>
    liveBody ((q.1.2,q.2),r.1)) entries test
  exact (map (snd R U)).comp active

theorem permits_poly : ComputableInPolyTime permits (encPair Ns R) B := by
  let A := encPair Ns R
  have inside : ComputableInPolyTime within A B := by
    unfold within
    exact allWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) =>
      p.1.contains l.1) (snd Ns R) (contains (fst A L).fst' (snd A L).fst')
  let pins := (map (fst N B)).comp (snd Ns R)
  let unique := (ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch.nodup_poly N).comp pins
  have complete := allWithInput (test := fun (p : List Nat × Clause Nat) v =>
      (p.2.map Prod.fst).contains v) (fst Ns R) (contains (pins.comp (fst A N)) (snd A N))
  exact bool_and' (bool_and' inside complete) unique

private theorem keySubset_poly : ComputableInPolyTime keySubset (encPair K K) B := by
  let A := encPair K K
  exact allWithInput (test := fun (p : Key × Key) x => p.2.contains x)
    (fst K K) (contains (fst A U).snd' (snd A U))

private theorem applicable_poly : ComputableInPolyTime applicable (encPair K EE) B := by
  let A := encPair K EE
  let a := fst A B
  let target := a.fst'
  let stored := a.snd'.fst'
  let yep := keySubset_poly.comp (target.prod stored)
  let nope := keySubset_poly.comp (stored.prod target)
  let condition := (snd K EE).snd'.snd'
  let prog := optionElimWithInput (body := fun (p : Key × Entry) b =>
    if b then keySubset (p.1,p.2.1) else keySubset (p.2.1,p.1)) condition
    (const false) ((snd A B).ite yep nope)
  exact prog.of_enc_eq (fun p => by cases h : p.2.2.2 with
    | none => simp [applicable,h]
    | some value => cases value <;> simp [applicable,h])

theorem reuseAnswer_poly : ComputableInPolyTime reuseAnswer (encPair T K) O := by
  let A := encPair T K
  let Ctx := fst A EE
  let row := snd A EE
  have find := findWithInput (test := fun (p : List Entry × Key) e => applicable (p.2,e))
    (fst T K) (applicable_poly.comp (Ctx.snd'.prod row))
  have prog := optionElimWithInput (body := fun (_ : List Entry × Key) (e : Entry) => e.2.2)
    find (const none) ((snd A EE).snd'.snd')
  exact prog.of_enc_eq (fun p => by cases h : p.1.find? (fun e => applicable (p.2,e)) <;>
    simp [reuseAnswer,h])

private theorem solveDecoded_poly : ComputableInPolyTime solveDecoded C O := by
  have small : ComputableInPolyTime narrow C B :=
    allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2))
      id' (unary_le' ((length_list L).comp (snd C R)) (const 2))
  exact small.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) decideSmall_poly

private theorem record_poly : ComputableInPolyTime record (encPair (encPair W T) K) T := by
  let A := encPair (encPair W T) K
  let ctx := fst (encPair W T) K
  let history := ctx.snd'
  let key := snd (encPair W T) K
  let all := ctx.fst'.fst'
  let cached := reuseAnswer_poly.comp (history.prod key)
  let solve := solveDecoded_poly.comp (retain_poly.comp (all.prod key))
  let fresh := cons' (key.prod ((const true).prod solve)) history
  let inp := fst A B
  let carried := (optionSome B).comp (snd A B)
  let inferred := cons' ((key.comp inp).prod ((const false).prod carried)) (history.comp inp)
  let prog := optionElimWithInput (body := fun (p : (Work × List Entry) × Key) b =>
    (p.2,(false,some b)) :: p.1.2) cached fresh inferred
  exact prog.of_enc_eq (fun p => by cases h : reuseAnswer (p.1.2,p.2) <;> simp [record,h,decode])

private theorem record_size (w : Work) (h : List Entry) (k : Key) :
    (T (record ((w,h),k))).length ≤ (T h).length + (4 * (K k).length + 20) := by
  have one (a : Bool) (v : Option Bool) :
      (T ((k,(a,v)) :: h)).length ≤ (T h).length + (4 * (K k).length + 20) := by
    have ba : (B a).length = 1 := rfl
    have bv : (O v).length ≤ 2 := by
      cases v with
      | none => decide
      | some b => cases b <;> decide
    simp only [T,EE,encPair_apply,encList_cons,List.length_append,length_frame,ba]
    omega
  unfold record
  dsimp only
  split <;> apply one

theorem evaluate_poly : ComputableInPolyTime evaluate W T := by
  refine foldlWithInput_of_bounded_growth (encA := K) (encL := Ks) (encB := T)
    (list := Prod.snd) (step := fun w h k => record ((w,h),k))
    (growth := fun w => 4 * (W w).length + 20) (const []) ⟨snd C Ks,record_poly,inferInstance,inferInstance⟩
    ⟨(PolyBounded.const 4 |>.mul PolyBounded.self).add (.const 20),?_⟩
  intro w h k uses
  have size : (K k).length ≤ (W w).length :=
    (length_le_encList_of_mem K uses).trans (length_le_encPair_right C Ks w)
  exact (record_size w h k).trans (by omega)

private theorem distinctKeys_poly : ComputableInPolyTime distinctKeys Is Ks := by
  have known := filterWithInput (test := fun (_ : List Indexed) row => row.2.isSome) id'
    (optionIsSome (snd Is I).snd')
  let read := optionGetDWithInput (snd R (encOption K)) (const [])
  exact (AutarkyProfile.dedup_poly K).comp ((map read).comp known)

theorem classify_poly : ComputableInPolyTime classify (encPair E C) Q := by
  let V := encPair E C
  let M := encPair (encPair E BookEncoding) C
  let roots := (fst E C).prod (prepareBook_poly.comp (fst E C))
  let prepare := roots.prod (snd E C)
  let work := fst M R
  let pins := snd M R
  let allowed := permits_poly.comp (work.fst'.fst'.fst'.prod pins)
  let code := signature_poly.comp (work.fst'.snd'.prod pins)
  let put := pins.prod (allowed.ite ((optionSome K).comp code) (const none))
  have cases := mapWithInput (f := fun (p : (Ready × Book) × List (Clause Nat)) pins =>
    (pins,if permits (p.1.1.1,pins) then some (signature (p.1.2,pins)) else none))
    (snd (encPair E BookEncoding) C) put
  let shared := fst (encPair E BookEncoding) C
  exact (shared.fst'.prod (shared.snd'.fst'.prod cases)).comp prepare

private theorem answerCase_poly : ComputableInPolyTime answerCase (encPair (encPair E T) I) O := by
  let A := encPair (encPair E T) I
  let req := snd (encPair E T) I
  let prior := fst (encPair E T) I
  let fallback := solveCriticalOn_poly.comp (prior.fst'.prod req.fst')
  let args := fst A K
  let learned := reuseAnswer_poly.comp (args.fst'.snd'.prod (snd A K))
  let chosen := optionElimWithInput (body := fun (_ : ((Ready × List Entry) × Indexed) × Key) b =>
    some b) learned (fallback.comp args) ((optionSome B).comp (snd (encPair A K) B))
  let program := optionElimWithInput (body := fun (p : (Ready × List Entry) × Indexed) k =>
    (reuseAnswer (p.1.2,k)).elim (solveCriticalOn (p.1.1,p.2.1)) some) req.snd' fallback chosen
  exact program.of_enc_eq (fun p => by cases h : p.2.2 with
    | none => simp [answerCase,h]
    | some k => cases known : reuseAnswer (p.1.2,k) <;> simp [answerCase,h,known])

theorem useTable_poly : ComputableInPolyTime useTable Q (encList O) := by
  let req := (snd E (encPair C Is)).snd'
  let base := (snd E (encPair C Is)).fst'
  let known := evaluate_poly.comp (base.prod (distinctKeys_poly.comp req))
  let param := (fst E (encPair C Is)).prod known
  let input := encPair (encPair E T) Is
  let single := answerCase_poly.comp ((fst input I).fst'.prod (snd input I))
  let scan := mapWithInput (f := fun (z : (Ready × List Entry) × List Indexed) i => answerCase (z.1,i))
    (snd (encPair E T) Is) single
  exact scan.comp (param.prod req)

theorem batchShared_poly :
    ComputableInPolyTime batchShared (encPair (encPair (encPair C Ns) Ns) C) (encList O) :=
  useTable_poly.comp (classify_poly.comp prepareCritical_poly)

#print axioms evaluate_poly
#print axioms batchShared_poly

end CanonicalResidual.CNFPinHall.CofactorKeys
