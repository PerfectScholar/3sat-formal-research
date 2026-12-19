import ResidualBinaryTorsoCenterContraction

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev O := encOption C
private abbrev Reply := encOption B
private abbrev P := encPair (encPair Reply Reply) (encPair Reply Reply)

set_option maxHeartbeats 500000

theorem touches_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => touches p.1 p.2) (encPair E R) B := by
  let a := (fst (encPair E R) L).fst'
  let v := (snd (encPair E R) L).fst'
  exact anyWithInput (test := fun (q : Pins × Clause Nat) l => l.1 == q.1.1 || l.1 == q.1.2)
    (snd E R) (bool_or' (beq v a.fst') (beq v a.snd'))

theorem hit_poly (b : Bits) : ComputableInPolyTime (fun p : Pins × Clause Nat => hit p.1 b p.2) (encPair E R) B := by
  let p := fst E R
  let r := snd E R
  exact bool_or' (contains r (p.fst'.prod (const b.1 (encOut := B))))
    (contains r (p.snd'.prod (const b.2 (encOut := B))))

private theorem dropped_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => dropped p.1 p.2) (encPair E R) B :=
  bool_and' (hit_poly (false,true)) (hit_poly (true,false))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem step_poly : ComputableInPolyTime (fun t : (Pins × Option (CNF Nat)) × Clause Nat => step t.1.1 t.1.2 t.2)
    (encPair (encPair E O) R) O := by
  let I := encPair (encPair E O) R
  let get := (fst (encPair E O) R).snd'
  let input := fst I C
  let row := input.snd'
  let data := input.fst'.fst'.prod row
  let acc := snd I C
  let someOut := optionSome C
  have keep := someOut.comp (cons' row acc)
  have drop := (dropped_poly.comp data).ite (someOut.comp acc) (const none)
  have run := (touches_poly.comp data).ite drop keep
  have machine := optionElimWithInput (body := fun (w : (Pins × Option (CNF Nat)) × Clause Nat) acc =>
    if touches w.1.1 w.2 then (if dropped w.1.1 w.2 then some acc else none) else some (w.2 :: acc))
    get (const none) run
  exact machine.of_enc_eq fun w => by cases w.1.2 <;> simp [step]

private theorem step_growth (q : Query) (a : Option (CNF Nat)) (r : Clause Nat) (hr : r ∈ q.1) :
    (O (step q.2 a r)).length ≤ (O a).length + ((Q q).length + (Q q).length + 1) := by
  have bound : (R r).length ≤ (Q q).length := (length_le_encList_of_mem R hr).trans (length_le_encPair_left C E q)
  cases a with
  | none => simp only [step,encOption_none,List.length_nil]; omega
  | some xs =>
    change (O (if touches q.2 r then (if dropped q.2 r then some xs else none) else some (r :: xs))).length ≤ _
    split
    · split <;> simp only [encOption_some,encOption_none,List.length_cons,List.length_nil] <;> omega
    · change (encOption (encList R) (some (r :: xs))).length ≤
        (encOption (encList R) (some xs)).length + ((Q q).length + (Q q).length + 1)
      simp only [encOption_some,List.length_cons,encList_cons,List.length_append,length_frame]
      omega

attribute [local irreducible] ComputableInPolyTime in
theorem strip_poly : ComputableInPolyTime strip Q O := by
  have budget : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length + (Q q).length + 1) :=
    (PolyBounded.self.add PolyBounded.self).add (.const 1)
  have scan := foldlWith_of_bounded_growth (step := step) (snd C E) (fst C E) (const (some ([] : CNF Nat)))
    step_poly budget step_growth
  have finish := optionMapWithInput (f := fun (_ : Option (CNF Nat)) f => f.reverse)
    (id' (encIn := O)) ((listReverse R).comp (snd O C))
  exact finish.comp scan

private theorem guess_poly : ComputableInPolyTime guess R E := by
  have atSlot (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L := by
    rw [show (fun r : Clause Nat => r.getD i (0,false)) = fun r => r[i]?.getD (0,false)
      from funext fun _ => List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const i) (0,false)
  exact (atSlot 0).fst'.prod (atSlot 1).fst'

private theorem link_poly : ComputableInPolyTime (fun p : Pins × Nat => link p.1 p.2) (encPair E N) R := by
  let p := fst E N
  let t := const true (encOut := B) (encIn := encPair E N)
  exact cons' ((snd E N).prod t) (cons' (p.fst'.prod t) (cons' (p.snd'.prod t) (const [])))

private theorem certificate_poly : ComputableInPolyTime
    (fun p : Pins × Pins => certificate p.1 p.2) (encPair E E) C := by
  let p := fst E E
  let a := snd E E
  have guardMachine := Guards.screen_poly.comp (a.prod (const true (encOut := B)))
  let u := link_poly.comp (p.prod a.fst')
  let v := link_poly.comp (p.prod a.snd')
  let inverse := PairedCenters.flip_poly
  exact listAppend' guardMachine (cons' u (cons' (inverse.comp u)
    (cons' v (cons' (inverse.comp v) (const [])))))

private theorem witnessed_poly : ComputableInPolyTime (fun p : Query × Pins => witnessed p.1 p.2) (encPair Q E) B := by
  let q := fst Q E
  have cert := certificate_poly.comp (q.snd'.prod (snd Q E))
  let data := fst (encPair Q E) R
  exact allWithInput (test := fun (p : Query × Pins) r => p.1.1.contains r) cert
    (contains data.fst'.fst' (snd (encPair Q E) R))

theorem has_guard_poly : ComputableInPolyTime hasGuard Q B :=
  anyWithInput (test := fun q r => witnessed q (guess r)) (fst C E)
    (witnessed_poly.comp ((fst Q R).prod (guess_poly.comp (snd Q R))))

attribute [local irreducible] strip hasGuard ComputableInPolyTime encPair encList in
theorem prepare_poly : ComputableInPolyTime prepare Q O := by
  let W := encPair Q O
  let src := (fst W C).fst'
  let result := snd W C
  have acceptable := (has_guard_poly.comp src).ite ((optionSome C).comp result) (const none)
  have finish := optionElimWithInput (body := fun (w : Query × Option (CNF Nat)) f =>
    if hasGuard w.1 then some f else none) (snd Q O) (const none) acceptable
  have pass := finish.comp (id'.prod strip_poly)
  let p := snd C E
  exact ((beq p.fst' p.snd').ite (const none) pass).of_enc_eq fun q => by
    cases h : strip q <;> simp [prepare,h]

private theorem profile_reply_poly : ComputableInPolyTime (fun f : CNF Nat =>
    let ans := Articulation.Contraction.Sweep.solve f
    ((some false,ans),(ans,some false))) C P := by
  let no := const (some false) (encIn := Reply) (encOut := Reply)
  let pack := (no.prod (id' (encIn := Reply))).prod ((id' (encIn := Reply)).prod no)
  exact pack.comp Articulation.Contraction.Sweep.solve_poly

theorem profile_poly : ComputableInPolyTime profile Q (encOption P) := by
  have finish := optionMapWithInput (f := fun (_ : Option (CNF Nat)) f =>
    let ans := Articulation.Contraction.Sweep.solve f
    ((some false,ans),(ans,some false))) (id' (encIn := O)) (profile_reply_poly.comp (snd O C))
  exact finish.comp prepare_poly

private theorem choose_poly : ComputableInPolyTime (fun w : (CNF Nat × Option (CNF Nat)) × Pins => choose w.1.1 w.1.2 w.2)
    (encPair (encPair C O) E) O := by
  let acc := fst (encPair C O) E
  let saved := acc.snd'
  let p := snd (encPair C O) E
  have next := prepare_poly.comp (acc.fst'.prod p)
  exact ((optionIsSome saved).ite saved next).of_enc_eq fun w => by
    obtain ⟨⟨f,s⟩,p⟩ := w
    cases s <;> rfl

private theorem choose_growth (f : CNF Nat) (s : Option (CNF Nat)) (p : Pins) :
    (O (choose f s p)).length ≤ (O s).length + ((C f).length + 1) := by
  cases s with
  | some a => exact Nat.le_add_right ..
  | none =>
    unfold choose
    rw [Option.orElse_none]
    cases h : prepare (f,p) with
    | none => exact Nat.le_add_right ..
    | some body =>
      have shape := (strip_some.mp (prepare_some.mp h).2.1).2
      have size : (C body).length ≤ (C f).length := by
        rw [← shape]
        exact length_encList_sublist R List.filter_sublist
      simp only [encOption_some,encOption_none,List.length_cons,List.length_nil]
      omega

theorem plan_poly : ComputableInPolyTime plan C O := by
  have cost := (PolyBounded.self : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length)).add (.const 1)
  exact foldlWith_of_bounded_growth (step := choose) id' TwoCut.candidates_poly (const none) choose_poly cost
    (fun f s p _ => choose_growth f s p)

theorem solve_poly : ComputableInPolyTime solve C Reply := by
  have once := optionElimWithInput (body := fun (_ : Option (CNF Nat)) f => Articulation.Contraction.Sweep.solve f)
    id' (const none) (Articulation.Contraction.Sweep.solve_poly.comp (snd O C))
  exact (once.comp plan_poly).of_enc_eq fun f => by
    unfold solve
    cases h : plan f <;> simp [h]

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterContraction
