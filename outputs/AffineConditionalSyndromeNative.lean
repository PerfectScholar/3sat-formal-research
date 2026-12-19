import AffineConditionalSyndromeAdvanceNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! Fixed polynomial bit time with a unary state-count budget, including suffix span tests. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev T := encBool
private abbrev OS := encOption S
abbrev Params := Nat × Bits
private abbrev P := encPair U W
abbrev State := Blocks × Option Options
private abbrev M := encPair B OS
abbrev Request := Params × Blocks
abbrev encRequest := encPair P B

def step (p : Params) (state : State) : State :=
  match state.1 with
  | [] => state
  | block :: rest => (rest,state.2.bind (fun old => limit p.1 p.2 old block rest))

attribute [local irreducible] limit

set_option maxHeartbeats 800000 in
private theorem step_poly : ComputableInPolyTime (fun q : Params × State => step q.1 q.2)
    (encPair P M) M := by
  let I := encPair P M
  let rowInput := encPair I S
  let cur := fst I S
  let block := snd I S
  let tailOf : ComputableInPolyTime (fun ls : Blocks => ls.tail) B B :=
    tail (encA := S) (encL := B)
  let tailRest := tailOf.comp cur.snd'.fst'
  let cells := cur.snd'.snd'
  let param := (fst rowInput S).fst'.fst'
  let old := snd rowInput S
  let data := param.fst'.prod (param.snd'.prod (old.prod ((block.comp (fst rowInput S)).prod (tailRest.comp (fst rowInput S)))))
  have result : ComputableInPolyTime (fun q : (Params × State) × Options =>
      q.1.2.2.bind (fun pts => limit q.1.1.1 q.1.1.2 pts q.2 q.1.2.1.tail)) rowInput OS := by
    apply (optionElimWithInput (body := fun (q : (Params × State) × Options) pts =>
      limit q.1.1.1 q.1.1.2 pts q.2 q.1.2.1.tail) cells (const none) (limit_poly.comp data)).of_enc_eq
    intro q
    cases q.1.2.2 <;> rfl
  let head := (ComputableInPolyTime.head? (encL := B) S).comp (snd P M).fst'
  apply (optionElimWithInput (body := fun (q : Params × State) block =>
    (q.2.1.tail,q.2.2.bind (fun pts => limit q.1.1 q.1.2 pts block q.2.1.tail)))
    head (snd P M) (tailRest.prod result)).of_enc_eq
  rintro ⟨par,rest,states⟩
  cases rest <;> rfl

def init (q : Request) : State := (q.2,some [zeroWord q.1.2])

private def bounded (q : Request) (st : State) : Prop :=
  st.1.Sublist q.2 ∧ ∀ rows, st.2 = some rows →
    rows.length ≤ q.1.1+1 ∧ ∀ w ∈ rows, w.length = q.1.2.length

private theorem step_bounded {q : Request} {st : State} (good : bounded q st) :
    bounded q (step q.1 st) := by
  obtain ⟨⟨cap,target⟩,whole⟩ := q
  obtain ⟨rest,states⟩ := st
  cases rest with
  | nil => exact good
  | cons block rest =>
    refine ⟨(List.sublist_cons_self _ _).trans good.1,?_⟩
    intro rows equal
    cases states with
    | none => contradiction
    | some old =>
      have out := limit_some equal
      exact ⟨out.2.trans (Nat.le_succ _),fun w used => advance_width (out.1 ▸ used)⟩

private theorem reachable_bounded (q : Request) (i : Nat) :
    bounded q ((step q.1)^[i] (init q)) := by
  induction i with
  | zero => simp [init,bounded,zeroWord]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact step_bounded ih

private theorem encoding_bound (q : Request) (st : State) (good : bounded q st) :
    (M st).length ≤ 2*(encRequest q).length + 2 +
      ((encRequest q).length+1)*(2*(encRequest q).length+1) := by
  let n := (encRequest q).length
  have input : (B q.2).length ≤ n := length_le_encPair_right P B q
  have left : (B st.1).length ≤ n := (length_encList_sublist S good.1).trans input
  have pSize := length_le_encPair_left P B q
  have cap : q.1.1 ≤ n := by
    have size := (length_le_encPair_left U W q.1).trans pSize
    simpa only [encUnary_apply,List.length_replicate] using size
  have word : q.1.2.length ≤ n := (length_le_encPair_right U W q.1).trans pSize
  have kept : (OS st.2).length ≤ (n+1)*(2*n+1)+1 := by
    cases out : st.2 with
    | none => simp
    | some rows =>
      obtain ⟨count,width⟩ := good.2 rows out
      have encSize : (S rows).length ≤ rows.length*(2*q.1.2.length+1) :=
        length_encList_le W rows (fun x hx => by rw [encBits_apply,width x hx])
      have total := encSize.trans (Nat.mul_le_mul (Nat.add_le_add_right cap 1 |> count.trans)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 word) 1))
      simp only [encOption_some,List.length_cons]
      omega
  rw [length_encPair]
  change 2*(B st.1).length + 1 + (OS st.2).length ≤ 2*n+2+(n+1)*(2*n+1)
  omega

private theorem stateBudget_poly {A : Type} (enc : A ↪ List Bool) :
    PolyBounded (fun q => (enc q).length) (fun q =>
      2*(enc q).length+2 + ((enc q).length+1)*(2*(enc q).length+1)) := by
  let a : PolyBounded (fun q : A => (enc q).length) (fun q => 2*(enc q).length+1) :=
    ((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)
  exact ((a.add (.const 1)).add ((PolyBounded.self.add (.const 1)).mul a))

abbrev encFrontierRequest := encPair encRequest encUnary

/-- Run only a specified prefix, while all remaining blocks still participate in span pruning. -/
def frontierAfter (q : Request × Nat) : Option Options :=
  (((step q.1.1)^[q.2]) (init q.1)).2

set_option maxHeartbeats 650000 in
theorem frontierAfter_poly : ComputableInPolyTime frontierAfter encFrontierRequest OS := by
  let request := fst encRequest U
  let param := request.fst'
  let rows := request.snd'
  let zero := (bitsReplicate false).comp (length_bits.comp param.snd')
  have first : ComputableInPolyTime (fun q : Request × Nat => init q.1) encFrontierRequest M :=
    rows.prod ((optionSome S).comp (cons' zero (const ([] : Options))))
  have bound (q : Request × Nat) (i : Nat) :
      (M ((step q.1.1)^[i] (init q.1))).length ≤
        2*(encFrontierRequest q).length+2 +
          ((encFrontierRequest q).length+1)*(2*(encFrontierRequest q).length+1) := by
    let n := (encRequest q.1).length
    let m := (encFrontierRequest q).length
    have le : n ≤ m := length_le_encPair_left encRequest U q
    have b := encoding_bound q.1 _ (reachable_bounded q.1 i)
    change (M ((step q.1.1)^[i] (init q.1))).length ≤ 2*n+2+(n+1)*(2*n+1) at b
    refine b.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  exact (iterateWith param (snd encRequest U) first step_poly
    (stateBudget_poly encFrontierRequest) (fun q i _ => bound q i)).snd'

private theorem iterate_read (cap : Nat) (target : Bits) (blocks : Blocks) (states : Option Options) :
    (((step (cap,target))^[blocks.length] (blocks,states)).2.map fun pts => pts.contains target) =
      states.bind (fun pts => runFrom cap target pts blocks) := by
  induction blocks generalizing states with
  | nil => cases states <;> rfl
  | cons row rest ih =>
    rw [List.length_cons,Function.iterate_succ_apply,step,ih]
    cases states with
    | none => rfl
    | some ts => rfl

set_option maxHeartbeats 650000 in
theorem run_poly : ComputableInPolyTime
    (fun q : Request => run q.1.1 q.1.2 q.2) encRequest (encOption T) := by
  let ps := fst P B
  let b := snd P B
  let bits := (bitsReplicate false).comp (length_bits.comp ps.snd')
  have initialise : ComputableInPolyTime init encRequest M :=
    b.prod ((optionSome S).comp (cons' bits (const ([] : Options))))
  let execute := iterateWith ps ((length_list S).comp b) initialise step_poly (stateBudget_poly encRequest)
    (fun q i _ => encoding_bound q _ (reachable_bounded q i))
  have pick : ComputableInPolyTime (fun q : Request × Options => q.2.contains q.1.1.2)
      (encPair encRequest S) T := contains (snd encRequest S) (ps.snd'.comp (fst encRequest S))
  have answer : ComputableInPolyTime (fun q : Request × Options => some (q.2.contains q.1.1.2))
      (encPair encRequest S) (encOption T) := (optionSome T).comp pick
  apply (optionElimWithInput (body := fun (q : Request) (states : Options) => some (states.contains q.1.2))
    execute.snd' (const none) answer).of_enc_eq
  intro q
  let final := ((step q.1)^[q.2.length] (init q)).2
  have eq : final.map (fun pts => pts.contains q.1.2) = run q.1.1 q.1.2 q.2 :=
    iterate_read q.1.1 q.1.2 q.2 (some [zeroWord q.1.2])
  apply congrArg (encOption T)
  change run q.1.1 q.1.2 q.2 = final.elim none (fun pts => some (pts.contains q.1.2))
  rw [← eq]
  cases final <;> rfl

abbrev Instance := Bits × Blocks
abbrev encInstance := encPair W B

def adaptive (q : Instance) : Option Bool :=
  run ((encInstance q).length+1) q.1 q.2

theorem adaptive_poly : ComputableInPolyTime adaptive encInstance (encOption T) :=
  run_poly.comp (((unary_add' (encoding_length encInstance) (const 1)).prod (fst W B)).prod (snd W B))

theorem adaptive_exact {q : Instance} {b : Bool} (ok : adaptive q = some b) :
    b = true ↔ ofList q.1.length q.1 ∈ choices q.1.length q.2 :=
  run_exact ok

theorem adaptive_total_log {q : Instance}
    (small : ∀ i ≤ q.2.length,
      cutRank (span q.1.length (q.2.take i).flatten)
        (span q.1.length (q.2.drop i).flatten) ≤
          Nat.log 2 ((encInstance q).length+1)) : ∃ b, adaptive q = some b := by
  apply run_within_cutBudget
  intro i hi
  simp only [List.nil_append]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (small i hi)).trans
    (Nat.pow_log_le_self 2 (by omega))

end BooleanWitnessAlgebra.Conditional.Syndrome
