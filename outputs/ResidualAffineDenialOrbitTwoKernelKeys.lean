import ResidualAffineDenialOrbitCells

/-! A joint affine system can be checked by matching one key per cell.
A relative basis of the right observations exposes the coordinates that
can change independently while the left word is fixed. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (select holds_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 17000
set_option maxHeartbeats 3900000

def pinned (key : Equations) (word : Word) : Equations :=
  (key.zip word).map fun (e,b) => rowWith b e

theorem pinned_length {key : Equations} {w : Word} (size : w.length = key.length) :
    (pinned key w).length = key.length := by simp [pinned,List.length_zip,size]

theorem pinned_exact {key : Equations} {w : Word} (size : w.length = key.length) (a : Assignment) :
    (pinned key w).Holds a ↔ signature key a = w := by
  induction key generalizing w with
  | nil =>
    have empty : w = [] := List.length_eq_zero_iff.mp size
    subst w
    simp [pinned,signature,AffineSystem.Holds]
  | cons e es ih =>
    cases w with
    | nil => simp at size
    | cons b bs =>
      rw [pinned,List.zip_cons_cons,List.map_cons,PairHalf.holds_cons]
      change (reading a e = b ∧ (pinned es bs).Holds a) ↔
        reading a e :: signature es a = b::bs
      rw [List.cons.injEq,ih (Nat.succ.inj size)]

theorem zero_pinned {key : Equations} {w : Word} (size : w.length = key.length) :
    zeroRows (pinned key w) = zeroRows key := by
  induction key generalizing w with
  | nil => rfl
  | cons e es ih =>
    cases w with
    | nil => simp at size
    | cons b bs =>
      change rowWith false e :: zeroRows (pinned es bs) = rowWith false e :: zeroRows es
      rw [ih (Nat.succ.inj size)]

theorem zero_append (a b : Equations) : zeroRows (a ++ b) = zeroRows a ++ zeroRows b :=
  List.map_append

theorem zero_idem (a : Equations) : zeroRows (zeroRows a) = zeroRows a := by
  simp only [zeroRows,List.map_map]
  rfl

theorem zero_on {a : Equations} (zero : ∀ e ∈ a,e.rhs = false) :
    zeroRows a = a := by
  calc
    _ = a.map id := List.map_congr_left fun e he => by
      simp only [rowWith,id_eq]
      obtain ⟨names,b⟩ := e
      have off : b = false := zero _ he
      rw [off]
    _ = a := List.map_id _

private theorem reading_zero (e : Eqn) : reading (fun _ => false) e = false := by
  change (e.vars.map fun _ => (0 : Bool)).sum = 0
  simp

theorem zero_live (a : Equations) : XORSAT.Satisfiable (zeroRows a) :=
  ⟨fun _ => false,(zeroRows_exact ..).mpr fun e _ => reading_zero e⟩

theorem word_add_cancel (x y : Word) (size : x.length = y.length) :
    addWord (addWord x y) y = x := Quotient.add_twice size

theorem signature_eq_zero {key : Equations} {a b : Assignment} :
    signature key a = signature key b ↔ (zeroRows key).Holds (moved a b) := by
  rw [zeroRows_exact]
  constructor
  · intro same e he
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
    have read := congrArg (fun w : Word => w[j]?) same
    have bit : reading a key[j] = reading b key[j] := by
      simpa only [signature,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq]
        using read
    rw [reading_add,bit]
    cases reading b key[j] <;> rfl
  · intro off
    apply List.map_congr_left
    intro e he
    have diff := off e he
    rw [reading_add] at diff
    exact (by decide : ∀ x y : Bool,x+y=false → x=y) _ _ diff

private theorem signature_fixed {key : Equations} {a h : Assignment} (off : (zeroRows key).Holds h) :
    signature key (moved a h) = signature key a := by
  apply List.map_congr_left
  intro e he
  rw [reading_add,(zeroRows_exact ..).mp off e he]
  exact add_zero _

theorem wordOf_ref {key region : Equations}
    (locks : ∀ h, (zeroRows region).Holds h → (zeroRows key).Holds h) {a : Assignment}
    (atA : region.Holds a) : wordOf key region = signature key a := by
  apply List.map_congr_left
  intro e he
  have fixed (b : Assignment) (atB : region.Holds b) : reading b e = reading a e := by
    have delta := (Parallels.translated region a b atA).mp atB
    have code := (signature_eq_zero (key := key)).mpr (locks _ delta)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have same := congrArg (fun w : Word => w[i]?) code
    simpa only [signature,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq]
      using same
  change (!(AffineWidthTwo.implies (region,Parallels.zeroRow e))) = reading a e
  cases result : reading a e
  · have yes : AffineWidthTwo.implies (region,Parallels.zeroRow e) = true :=
      (AffineWidthTwo.implies_exact ..).mpr fun b hb => (fixed b hb).trans result
    rw [yes]
    rfl
  · have no : AffineWidthTwo.implies (region,Parallels.zeroRow e) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have wrong : reading a e = false := (AffineWidthTwo.implies_exact ..).mp yes a atA
      exact Bool.noConfusion (result.symm.trans wrong)
    rw [no]
    rfl

def free (base left right : Equations) : Equations :=
  select (zeroRows (base ++ left)) (zeroRows right)

def leftRegion (base left : Equations) (x : Word) : Equations := base ++ pinned left x

def correction (base left freeRows : Equations) (y : Word) : Equations :=
  zeroRows (base ++ left) ++ pinned freeRows y

def leftMark (base left right freeRows : Equations) (x : Word) : Word :=
  wordOf right (leftRegion base left x ++ freeRows)

def rightMark (base left right freeRows : Equations) (y : Word) : Word :=
  let bits := wordOf freeRows (leftRegion base right y)
  addWord y (wordOf right (correction base left freeRows bits))

private theorem free_subset {base left right : Equations} :
    free base left right ⊆ zeroRows right := by
  intro e he
  exact List.mem_reverse.mp ((AffineRelativeBasis.select_sublist ..).subset he)

theorem free_zero (base left right : Equations) : zeroRows (free base left right) = free base left right :=
  zero_on fun e he => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (free_subset he)
    rfl

private theorem free_determined {base left right : Equations} {w : Word} (wide : w.length = right.length) :
    ∀ h, (zeroRows (leftRegion base right w)).Holds h → (zeroRows (free base left right)).Holds h := by
  intro h quiet
  rw [leftRegion,zero_append,zero_pinned wide,holds_append] at quiet
  rw [free_zero]
  exact fun e he => quiet.2 e (free_subset he)

private theorem right_determined {base left right : Equations} {h : Assignment}
    (baseH : (zeroRows (base ++ left)).Holds h) (freeH : (free base left right).Holds h) :
    (zeroRows right).Holds h :=
  (AffineRelativeBasis.select_exact (zeroRows (base ++ left)) (zeroRows right) h baseH).mp freeH

private theorem left_mark_model {base left right : Equations} {x : Word}
    (wide : x.length = left.length) (a : Assignment)
    (atA : (leftRegion base left x ++ free base left right).Holds a) :
    leftMark base left right (free base left right) x = signature right a := by
  apply wordOf_ref _ atA
  intro h quiet
  rw [zero_append,holds_append,free_zero,leftRegion,zero_append,zero_pinned wide] at quiet
  exact right_determined (by rw [zero_append]; exact quiet.1) quiet.2

private theorem correction_model {base left right : Equations} {bits : Word}
    (wide : bits.length = (free base left right).length) {a : Assignment}
    (atA : (correction base left (free base left right) bits).Holds a) :
    wordOf right (correction base left (free base left right) bits) = signature right a := by
  apply wordOf_ref _ atA
  intro h quiet
  rw [correction,zero_append,zero_idem,zero_pinned wide,free_zero,holds_append] at quiet
  exact right_determined quiet.1 quiet.2

theorem zero_free_left {base left right : Equations} {x : Word}
    (live : XORSAT.Satisfiable (leftRegion base left x)) (wide : x.length = left.length) :
    XORSAT.Satisfiable (leftRegion base left x ++ free base left right) := by
  have region0 : zeroRows (leftRegion base left x) = zeroRows (base ++ left) := by
    rw [leftRegion,zero_append,zero_pinned wide,zero_append]
  let w : Word := List.replicate (free base left right).length false
  have size : w.length =
      (select (zeroRows (leftRegion base left x)) (zeroRows right)).length := by
    rw [region0]
    simp [w,free]
  obtain ⟨a,model,readout⟩ := selected_surjective live right w size
  have correct : signature (free base left right) a = w := by rwa [region0] at readout
  refine ⟨a,(holds_append ..).mpr ⟨model,?_⟩⟩
  have uniform : signature (free base left right) (fun _ => false) = w := by
    unfold signature w
    have same : (free base left right).map (reading (fun _ => false)) =
        (free base left right).map (fun _ => false) :=
      List.map_congr_left fun e _ => reading_zero e
    rw [same,List.map_const']
  have quiet := signature_eq_zero.mp (correct.trans uniform.symm)
  have fix : moved a (fun _ => false) = a := by
    funext v
    exact add_zero _
  rwa [fix,free_zero] at quiet

theorem correction_live (base left right : Equations) {bits : Word}
    (wide : bits.length = (free base left right).length) :
    XORSAT.Satisfiable (correction base left (free base left right) bits) := by
  have size : bits.length = (select (zeroRows (zeroRows (base ++ left))) (zeroRows right)).length := by
    rwa [zero_idem]
  obtain ⟨a,fit,code⟩ := selected_surjective (zero_live (base ++ left)) right bits size
  have readsFree : signature (free base left right) a = bits := by rwa [zero_idem] at code
  exact ⟨a,(holds_append ..).mpr ⟨fit,(pinned_exact wide a).mpr readsFree⟩⟩

theorem compatible_iff_marks {base left right : Equations} {x y : Word}
    (wideX : x.length = left.length) (wideY : y.length = right.length)
    (liveX : XORSAT.Satisfiable (leftRegion base left x)) :
    XORSAT.Satisfiable (leftRegion base left x ++ pinned right y) ↔
      leftMark base left right (free base left right) x = rightMark base left right (free base left right) y := by
  let fr := free base left right
  let bits := wordOf fr (leftRegion base right y)
  have widthBits : bits.length = fr.length := List.length_map _
  obtain ⟨c,cModel⟩ := correction_live base left right widthBits
  obtain ⟨cBase,cRead⟩ := (holds_append ..).mp cModel
  have cReadout : signature fr c = bits := (pinned_exact widthBits c).mp cRead
  have rightCode : rightMark base left right fr y = addWord y (signature right c) :=
    congrArg (addWord y) (correction_model widthBits cModel)
  have sizeRight : y.length = (signature right c).length := wideY.trans (signature_length ..).symm
  constructor
  · rintro ⟨a,aModel⟩
    obtain ⟨aLeft,aRight⟩ := (holds_append ..).mp aModel
    have baseA := ((holds_append ..).mp aLeft).1
    have rightA : (leftRegion base right y).Holds a := (holds_append ..).mpr ⟨baseA,aRight⟩
    have aReadout : signature fr a = bits := (wordOf_ref (free_determined wideY) rightA).symm
    have off := signature_eq_zero.mp (aReadout.trans cReadout.symm)
    have kept : (zeroRows (leftRegion base left x)).Holds c := by
      rwa [leftRegion,zero_append,zero_pinned wideX,← zero_append]
    have model : (leftRegion base left x ++ fr).Holds (moved a c) :=
      (holds_append ..).mpr ⟨(zeroRows_preserve kept a).mpr aLeft,by rwa [free_zero] at off⟩
    rw [left_mark_model wideX _ model,rightCode,signature_shift,(pinned_exact wideY a).mp aRight]
  · intro matched
    obtain ⟨a,model⟩ := zero_free_left liveX wideX
    have kept : (zeroRows (leftRegion base left x)).Holds c := by
      rwa [leftRegion,zero_append,zero_pinned wideX,← zero_append]
    refine ⟨moved a c,(holds_append ..).mpr
      ⟨(zeroRows_preserve kept a).mpr ((holds_append ..).mp model).1,?_⟩⟩
    apply (pinned_exact wideY _).mpr
    rw [signature_shift,← left_mark_model wideX a model,matched,rightCode,word_add_cancel _ _ sizeRight]

#print axioms pinned_exact
#print axioms wordOf_ref
#print axioms zero_free_left
#print axioms correction_live
#print axioms compatible_iff_marks

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels
