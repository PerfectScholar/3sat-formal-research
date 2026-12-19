import ModThreePairMasksParallelPivot
import ModThreePairMasksPeelNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot

open Cslib.Logic.PL Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime
open Peel (reads owners erase)

private abbrev E := encElem
private abbrev W := encWord
private abbrev U := encUnary
private abbrev B := encBool
private abbrev D := encPair B (encPair B B)
private abbrev R := encRow
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev J := encPair Q U

set_option maxHeartbeats 2500000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private theorem scale_poly :
    ComputableInPolyTime (fun p : Nat × Row => scale p.1 p.2) (encPair U R) E :=
  listGetDWithInput (rowCoeffs_poly.comp (snd U R)) (fst U R) 0

theorem scaled_poly :
    ComputableInPolyTime (fun p : Nat × Row => scaled p.1 p.2) (encPair U R) W := by
  let I := encPair U R
  have mul : ComputableInPolyTime (fun p : F × F => p.1 * p.2) (encPair E E) E := .of_finite _
  exact mapWithInput (f := fun (p : Nat × Row) c => scale p.1 p.2 * c)
    (rowCoeffs_poly.comp (snd U R)) (mul.comp ((scale_poly.comp (fst I E)).prod (snd I E)))

private theorem pole_poly :
    ComputableInPolyTime (fun p : Nat × Row => pole p.1 p.2) (encPair U R) E := by
  have product : ComputableInPolyTime (fun p : F × F => p.1 * (p.2 + 2)) (encPair E E) E := .of_finite _
  exact product.comp (scale_poly.prod (rowRhs_poly.comp (snd U R)))

private theorem blocked_poly :
    ComputableInPolyTime (fun p : (Nat × System) × F => blocked p.1.1 p.1.2 p.2) (encPair Q E) B := by
  let I := encPair Q E
  let p := fst I R
  let lhs := pole_poly.comp (p.fst'.fst'.prod (snd I R))
  exact anyWithInput (test := fun (p : (Nat × System) × F) r => pole p.1.1 r == p.2)
    (snd U S |>.comp (fst Q E)) (beq lhs p.snd')

theorem table_poly : ComputableInPolyTime (fun p : Nat × System => table p.1 p.2) Q D := by
  let one (v : F) := blocked_poly.comp (id'.prod (const v))
  exact (one 0).prod ((one 1).prod (one 2))

private theorem emit_poly : ComputableInPolyTime (fun p : List F × Table => emit p.1 p.2) (encPair W D) S := by
  let I := encPair W D
  let O := encOption E
  let P := encPair I O
  let selected := (show ComputableInPolyTime summary D (encOption O) from .of_finite _).comp (snd W D)
  let zeroed := (map (const (encIn := E) (encOut := E) (0 : F))).comp (fst W D)
  let impossible := cons' (rowMk_poly.comp (zeroed.prod (const 1))) (const [])
  have shift : ComputableInPolyTime (fun v : F => v - 2) E E := .of_finite _
  let exclude := cons' (rowMk_poly.comp (((fst P E).fst'.fst').prod (shift.comp (snd P E)))) (const [])
  let row := optionElimWithInput (body := fun (p : (List F × Table) × Option F) v => [⟨p.1.1,v-2⟩])
    (snd I O) (impossible.comp (fst I O)) exclude
  let run := optionElimWithInput (body := fun (p : List F × Table) (d : Option F) =>
    d.elim ([⟨p.1.map (fun _ => 0),1⟩] : System) (fun v => [⟨p.1,v-2⟩]))
    selected (const []) row
  refine run.of_enc_eq ?_
  intro p
  cases h : summary p.2 with
  | none => simp [emit,h]
  | some v => cases v <;> simp [emit,h]

theorem plan_poly : ComputableInPolyTime (fun p : Nat × System => plan p.1 p.2) Q (encOption S) := by
  let empty : ComputableInPolyTime (List.isEmpty (α := Row)) S B := by fun_prop
  let head := scaled_poly.comp ((fst U S).prod ((headD (encA := R) ⟨[],0⟩).comp (snd U S)))
  let P := encPair Q W
  let q := fst Q W
  let cs := snd Q W
  let param := fst P R
  let same := beq (scaled_poly.comp (param.fst'.fst'.prod (snd P R))) param.snd'
  let all := allWithInput (test := fun (p : (Nat × System) × List F) r => scaled p.1.1 r == p.2)
    q.snd' same
  let ready := bool_and' (bool_not.comp (empty.comp q.snd')) all
  let zeroed := listSetWithInput E cs q.fst' (const 0)
  let output := emit_poly.comp (zeroed.prod (table_poly.comp q))
  exact (ready.ite ((optionSome S).comp output) (const none)).comp (id'.prod head)

private theorem candidates_poly :
    ComputableInPolyTime (fun p : (Nat × System) × Nat => plan p.2 (owners p.1.2 p.2)) J (encOption S) :=
  let p := fst Q U
  let j := snd Q U
  let incident := Peel.owners_poly.comp (p.snd'.prod j)
  plan_poly.comp (j.prod incident)

theorem choose_poly : ComputableInPolyTime (fun p : Nat × System => choose p.1 p.2) Q (encOption U) :=
  findWithInput (test := fun (p : Nat × System) j => (plan j (owners p.2 j)).isSome)
    (unary_range' (fst U S)) (optionIsSome candidates_poly)

theorem step_poly : ComputableInPolyTime (fun p : Nat × System => step p.1 p.2) Q S := by
  let outside := Peel.erase_poly.comp ((fst Q U).snd'.prod (snd Q U))
  let patched := listAppend' (outside.comp (fst J S)) (snd J S)
  let after := optionElimWithInput (body := fun (p : (Nat × System) × Nat) out => replace p.1.2 p.2 out)
    candidates_poly (fst Q U).snd' patched
  let run := optionElimWithInput (body := fun (p : Nat × System) j =>
    (plan j (owners p.2 j)).elim p.2 (replace p.2 j)) choose_poly (snd U S) after
  exact run.of_enc_eq (fun p => by
    cases h : choose p.1 p.2 with
    | none => simp [step,h]
    | some j => cases out : plan j (owners p.2 j) <;> simp [step,h,out])

private theorem row_length (r : Row) : (R r).length = 10*r.coeffs.length + 3 := by
  have elem (a : F) : (E a).length = 2 := rfl
  simp only [R,encRow_apply,encRowFields,length_encPair]
  rw [show (W r.coeffs).length = 5*r.coeffs.length by
    simp [W,encWord,length_encList,elem,Nat.mul_comm]]
  simp [elem]
  omega

private theorem enc_cons_length (r : Row) (rows : System) :
    (S (r::rows)).length = (2*(R r).length+1) + (S rows).length := by
  change ((encList R) (r::rows)).length = _
  rw [encList_cons,List.length_append,length_frame]

private theorem size_partition (rows : System) (j : Nat) :
    (S (erase rows j)).length + (S (owners rows j)).length = (S rows).length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    cases h : reads r j
    · have outside : erase (r::rows) j = r :: erase rows j := by simp [Peel.erase,h]
      have inside : owners (r::rows) j = owners rows j := by simp [Peel.owners,h]
      simp only [outside,inside,enc_cons_length]
      omega
    · have outside : erase (r::rows) j = erase rows j := by simp [Peel.erase,h]
      have inside : owners (r::rows) j = r :: owners rows j := by simp [Peel.owners,h]
      simp only [outside,inside,enc_cons_length]
      omega

private theorem plan_encoding {j : Nat} {rs out : System} (hit : plan j rs = some out) :
    (S out).length ≤ (S rs).length := by
  obtain ⟨first,rest,shape,_,h⟩ := plan_spec hit
  rw [h,shape]
  let cs := (scaled j first).set j 0
  have eq : cs.length = first.coeffs.length := by simp [cs,scaled]
  change (S (emit cs (table j (first::rest)))).length ≤ (S (first::rest)).length
  unfold emit
  split
  · rw [enc_cons_length]
    change 0 ≤ _
    exact Nat.zero_le _
  all_goals simp only [enc_cons_length,row_length,List.length_map,eq,show (S []).length = 0 from rfl]; omega

theorem step_encoding (n : Nat) (rows : System) : (S (step n rows)).length ≤ (S rows).length := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j =>
    cases hit : plan j (owners rows j) with
    | none => simp [step,h,hit]
    | some out =>
      have packing := size_partition rows j
      have result := plan_encoding hit
      rw [step,h,Option.bind_some,hit,Option.map_some,Option.getD_some,replace]
      change ((encList R) (erase rows j ++ out)).length ≤ _
      rw [encList_append,List.length_append]
      exact (Nat.add_le_add_left result _).trans packing.le

private def keepStep (p : Nat × System) : Nat × System := (p.1,step p.1 p.2)

private theorem kept_iterate (n fuel : Nat) (rows : System) :
    ((keepStep^[fuel]) (n,rows)).2 = (step n)^[fuel] rows := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih _

theorem trim_poly : ComputableInPolyTime (fun q : Nat × System => trim q.1 q.2) Q S := by
  have kept : ComputableInPolyTime keepStep Q Q := (fst U S).prod step_poly
  have size (p : Nat × System) : (Q (keepStep p)).length ≤ (Q p).length := by
    change (Q (p.1,step p.1 p.2)).length ≤ (Q p).length
    simp only [Q,length_encPair]
    exact Nat.add_le_add_left (step_encoding p.1 p.2) _
  have loop : ComputableInPolyTime (fun p : Nat × System => (keepStep^[p.2.length]) p) Q Q :=
    .iterate_of_bounded_growth ((length_list encRow).comp (snd U S)) id' kept
      (growth := 0) (fun p => by simpa using size p)
  exact ((snd U S).comp loop).of_enc_eq (fun p => congrArg S (kept_iterate p.1 p.2.length p.2).symm)

end CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot
