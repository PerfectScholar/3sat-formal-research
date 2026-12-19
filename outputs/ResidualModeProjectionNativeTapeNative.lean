import ResidualModeProjectionNativeSolver

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.SemanticSupport
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev M := encFinEnum Mode
private abbrev Ms := encList M
private abbrev NN := encPair N N
private abbrev MM := encPair M M
private abbrev C := encPair NN MM
private abbrev Cs := encList C
private abbrev Ns := encList N
private abbrev T := encPair B (encPair Ns Cs)
private abbrev Tape := encList T
private abbrev S := encPair T Tape
private abbrev W := encPair N M
private abbrev Ws := encList W
private abbrev O := encOption Ws
private abbrev Pivot := encPair (encPair T N) Ns
private abbrev Contact := encPair (encPair (encPair T N) N) MM

private theorem present_poly :
    ComputableInPolyTime (fun p : Table × Cell => present p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair T C) B :=
  contains (fst T C).snd'.snd' (snd T C)

attribute [local irreducible] present in
private theorem toward_poly :
    ComputableInPolyTime (fun p : ((Table × Nat) × Nat) × (Mode × Mode) =>
      toward p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) Contact B := by
  let src := fst (encPair (encPair T N) N) MM
  let t := src.fst'.fst'
  let r := src.fst'.snd'
  let i := src.snd'
  let m := snd (encPair (encPair T N) N) MM
  let direct := present_poly.comp (t.prod ((r.prod i).prod m))
  let back := present_poly.comp (t.prod ((i.prod r).prod (m.snd'.prod m.fst')))
  exact bool_and' direct back

attribute [local irreducible] toward present in
private theorem eligible_poly :
    ComputableInPolyTime (fun p : (Table × Nat) × List Nat => eligible p.1.1 p.1.2 p.2) Pivot Ms := by
  let middle := encPair Pivot M
  let withI := encPair middle N
  let root := fst withI M
  let src := root.fst'.fst'
  let t := src.fst'.fst'
  let r := src.fst'.snd'
  let i := root.snd'
  let a := root.fst'.snd'
  let b := snd withI M
  let edge := toward_poly.comp (((t.prod r).prod i).prod (a.prod b))
  let one := anyWithInput (test := fun (p : (((Table × Nat) × List Nat) × Mode) × Nat) b =>
    toward p.1.1.1.1 p.1.1.1.2 p.2 p.1.2 b) (const modes) edge
  let all := allWithInput (test := fun (p : ((Table × Nat) × List Nat) × Mode) i =>
    modes.any (toward p.1.1.1 p.1.1.2 i p.2)) (fst Pivot M).snd' one
  let src := (fst Pivot M).fst'
  let a := snd Pivot M
  let diagonal := present_poly.comp (src.fst'.prod ((src.snd'.prod src.snd').prod (a.prod a)))
  exact filterWithInput (test := fun (p : (Table × Nat) × List Nat) a =>
    present p.1.1 p.1.2 p.1.2 a a && p.2.all (fun i => modes.any (toward p.1.1 p.1.2 i a)))
    (const modes) (bool_and' diagonal all)

attribute [local irreducible] toward in
private theorem keep_poly :
    ComputableInPolyTime (fun p : ((Table × Nat) × List Mode) × Cell =>
      keepCell p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair T N) Ms) C) B := by
  let input := encPair (encPair (encPair T N) Ms) C
  let params := fst input M
  let frame := params.fst'.fst'
  let c := params.snd'
  let a := snd input M
  let base := frame.fst'.prod frame.snd'
  let one := toward_poly.comp ((base.prod c.fst'.fst').prod (a.prod c.snd'.fst'))
  let two := toward_poly.comp ((base.prod c.fst'.snd').prod (a.prod c.snd'.snd'))
  let someMode := anyWithInput (test := fun (p : ((Table × Nat) × List Mode) × Cell) a =>
    toward p.1.1.1 p.1.1.2 p.2.1.1 a p.2.2.1 &&
      toward p.1.1.1 p.1.1.2 p.2.1.2 a p.2.2.2)
    (fst (encPair (encPair T N) Ms) C).snd' (bool_and' one two)
  let r := (fst (encPair (encPair T N) Ms) C).fst'.snd'
  let node := (snd (encPair (encPair T N) Ms) C).fst'
  exact bool_and' (bool_and' (bne node.fst' r) (bne node.snd' r)) someMode

private theorem empty_modes : ComputableInPolyTime (fun xs : List Mode => xs.isEmpty) Ms B :=
  (beq id' (const (encOut := Ms) [])).of_enc_eq (fun xs => by cases xs <;> rfl)

attribute [local irreducible] eligible keepCell in
theorem drop_poly :
    ComputableInPolyTime (fun p : (Table × Nat) × List Nat => drop p.1.1 p.1.2 p.2) Pivot T := by
  let input := encPair (encPair T N) Ms
  let t := (fst (encPair T N) Ms).fst'
  let prune := filterWithInput (test := fun (p : (Table × Nat) × List Mode) c =>
    keepCell p.1.1 p.1.2 p.2 c) t.snd'.snd' keep_poly
  let live := eligible_poly
  let origin := fst (encPair T N) Ns
  let result := prune.comp (origin.prod live)
  let good := bool_and' origin.fst'.fst' (bool_not.comp (empty_modes.comp live))
  exact good.prod ((snd (encPair T N) Ns).prod result)

private theorem empty_names : ComputableInPolyTime (fun xs : List Nat => xs.isEmpty) Ns B :=
  (beq id' (const (encOut := Ns) [])).of_enc_eq (fun xs => by cases xs <;> rfl)

attribute [local irreducible] drop in
theorem spin_poly : ComputableInPolyTime spin S S := by
  let t := fst T Tape
  let names := t.snd'.fst'
  let pivot := (headD (encA := N) (encL := Ns) 0).comp names
  let tail := (listTail N).comp names
  let small := drop_poly.comp ((t.prod pivot).prod tail)
  let left := small.prod (cons' t (snd T Tape))
  let select := (empty_names.comp names).ite id' left
  apply select.of_enc_eq
  intro s
  change S (spin s) = S (if s.1.2.1.isEmpty then s else (drop s.1 (s.1.2.1.headD 0) s.1.2.1.tail,s.1::s.2))
  unfold spin
  cases s.1.2.1 <;> rfl

private theorem norm_poly : ComputableInPolyTime normalized T T := by
  let data := snd B (encPair Ns Cs)
  exact (fst B (encPair Ns Cs)).prod (((AutarkyProfile.dedup_poly N).comp data.fst').prod data.snd')

private def limit (root : Table) (k : Nat) (s : Trail) : Prop :=
  (s.1.2.1.Sublist root.2.1 ∧ s.1.2.2.Sublist root.2.2) ∧
  (∀ t ∈ s.2, t.2.1.Sublist root.2.1 ∧ t.2.2.Sublist root.2.2) ∧ s.2.length ≤ k

private theorem limit_spin {root : Table} {k : Nat} {s : Trail}
    (fits : limit root k s) : limit root (k+1) (spin s) := by
  rcases fits with ⟨current,archive,amount⟩
  unfold spin
  split
  next => exact ⟨current,archive,amount.trans (Nat.le_succ _)⟩
  next shape =>
    refine ⟨⟨?_,List.filter_sublist.trans current.2⟩,?_,Nat.succ_le_succ amount⟩
    · have all := current.1
      rw [shape] at all
      exact (List.sublist_cons_self ..).trans all
    · intro t h
      rcases List.mem_cons.mp h with rfl | past
      · exact current
      · exact archive t past

private theorem frame_bound {root t : Table} (fits : t.2.1.Sublist root.2.1 ∧ t.2.2.Sublist root.2.2) :
    (T t).length ≤ (T root).length := by
  have keys : (Ns t.2.1).length ≤ (Ns root.2.1).length := length_encList_sublist N fits.1
  have cells : (Cs t.2.2).length ≤ (Cs root.2.2).length := length_encList_sublist C fits.2
  simp only [T,length_encPair,encBool_apply,List.length_singleton]
  omega

private def budget (root : Table) : Nat :=
  2 * (T root).length + 1 + root.2.1.length * (2 * (T root).length + 1)

private theorem budget_bound {root : Table} {k : Nat} {s : Trail}
    (count : k ≤ root.2.1.length) (fits : limit root k s) : (S s).length ≤ budget root := by
  have current := frame_bound fits.1
  have tape : (Tape s.2).length ≤ root.2.1.length * (2 * (T root).length + 1) :=
    (length_encList_le T s.2 (fun t ht => frame_bound (fits.2.1 t ht))).trans
      (Nat.mul_le_mul_right _ (fits.2.2.trans count))
  change (encPair T Tape s).length ≤ _
  rw [length_encPair]
  unfold budget
  omega

private theorem time_poly :
    ComputableInPolyTime (fun t : Table => t.2.1.length) T Y :=
  (length_list N).comp (snd B (encPair Ns Cs)).fst'

private theorem budget_poly : PolyBounded (fun t : Table => (T t).length) budget := by
  have frame : PolyBounded (fun t : Table => (T t).length) (fun t => 2*(T t).length+1) :=
    ((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)
  exact frame.add (time_poly.polyBounded.mul frame)

theorem packed_poly : ComputableInPolyTime packed T S :=
  (iterate_spec time_poly (norm_poly.prod (const [])) spin_poly limit
    (fun _ => ⟨⟨List.dedup_sublist _,List.Sublist.refl _⟩,by simp,by simp⟩)
    (fun _ _ _ _ h => limit_spin h) budget_poly (fun _ _ _ h ok => budget_bound h ok)).1

theorem lookup_reading_poly :
    ComputableInPolyTime (fun p : Reading × Nat => reading p.1 p.2) (encPair Ws N) M := by
  let source := fst (encPair Ws N) W
  let pair := snd (encPair Ws N) W
  let compare := beq pair.fst' source.snd'
  let choose := compare.ite ((optionSome M).comp pair.snd') (const none)
  let witness := findSome_poly (offer := fun (p : Reading × Nat) pair =>
    if pair.1 == p.2 then some pair.2 else none) (fst Ws N) choose
  exact optionGetDWithInput witness (const 0)

attribute [local irreducible] present toward reading in
private theorem accepts_pivot_poly :
    ComputableInPolyTime (fun p : (((Table × Nat) × List Nat) × Reading) × Mode =>
      acceptsPivot p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair Pivot Ws) M) B := by
  let arguments := encPair (encPair Pivot Ws) M
  let outer := fst arguments N
  let frame := outer.fst'.fst'.fst'
  let t := frame.fst'
  let r := frame.snd'
  let a := outer.snd'
  let i := snd arguments N
  let b := lookup_reading_poly.comp (outer.fst'.snd'.prod i)
  let compatible := toward_poly.comp (((t.prod r).prod i).prod (a.prod b))
  let others := allWithInput (test := fun (p : (((Table × Nat) × List Nat) × Reading) × Mode) i =>
    toward p.1.1.1.1 p.1.1.1.2 i p.2 (reading p.1.2 i)) (fst (encPair Pivot Ws) M).fst'.snd' compatible
  let src := (fst (encPair Pivot Ws) M).fst'.fst'
  let mode := snd (encPair Pivot Ws) M
  let diagonal := present_poly.comp (src.fst'.prod ((src.snd'.prod src.snd').prod (mode.prod mode)))
  exact bool_and' diagonal others

attribute [local irreducible] acceptsPivot in
private theorem choose_pivot_poly :
    ComputableInPolyTime (fun p : ((Table × Nat) × List Nat) × Reading =>
      (modes.find? (acceptsPivot p.1.1.1 p.1.1.2 p.1.2 p.2)).map fun a => (p.1.1.2,a)::p.2)
      (encPair Pivot Ws) O := by
  let d := encPair Pivot Ws
  let q := fst d M
  let a := snd d M
  let trial := accepts_pivot_poly.ite ((optionSome M).comp a) (const none)
  let pick := findSome_poly (offer := fun (p : ((Table × Nat) × List Nat) × Reading) a =>
    if acceptsPivot p.1.1.1 p.1.1.2 p.1.2 p.2 a then some a else none) (const modes) trial
  let save := cons' (q.fst'.fst'.snd'.prod a) q.snd'
  let answer := optionMapWithInput
    (f := fun (p : ((Table × Nat) × List Nat) × Reading) a => (p.1.1.2,a)::p.2) pick save
  apply answer.of_enc_eq
  intro p
  have same (c : List Mode) : c.find? (acceptsPivot p.1.1.1 p.1.1.2 p.1.2 p.2) =
      c.findSome? (fun a => if acceptsPivot p.1.1.1 p.1.1.2 p.1.2 p.2 a then some a else none) := by
    induction c with
    | nil => rfl
    | cons a c ih => cases yes : acceptsPivot p.1.1.1 p.1.1.2 p.1.2 p.2 a <;> simp [yes,ih]
  change O ((modes.find? (acceptsPivot p.1.1.1 p.1.1.2 p.1.2 p.2)).map _) = O ((modes.findSome? _).map _)
  rw [same]

attribute [local irreducible] acceptsPivot in
private theorem restore_body_poly :
    ComputableInPolyTime (fun p : Table × Reading => match p.1.2.1 with
      | [] => some p.2
      | r::tail => (modes.find? (acceptsPivot p.1 r tail p.2)).map fun a => (r,a)::p.2)
      (encPair T Ws) O := by
  let t := fst T Ws
  let w := snd T Ws
  let items := t.snd'.fst'
  let empty := empty_names.comp items
  let r := (headD (encA := N) (encL := Ns) 0).comp items
  let tail := (listTail N).comp items
  let nonempty := choose_pivot_poly.comp (((t.prod r).prod tail).prod w)
  let result := empty.ite ((optionSome Ws).comp w) nonempty
  apply result.of_enc_eq
  intro p
  change O (match p.1.2.1 with
      | [] => some p.2
      | r::tail => (modes.find? (acceptsPivot p.1 r tail p.2)).map fun a => (r,a)::p.2) =
    O (if p.1.2.1.isEmpty then some p.2 else
      (modes.find? (acceptsPivot p.1 (p.1.2.1.headD 0) p.1.2.1.tail p.2)).map
        fun a => (p.1.2.1.headD 0,a)::p.2)
  cases p.1.2.1 <;> rfl

attribute [local irreducible] acceptsPivot in
theorem restore_poly : ComputableInPolyTime (fun p : Table × Option Reading => restore p.1 p.2)
    (encPair T O) O := by
  let pre := encPair T O
  let q := fst pre Ws
  let w := snd pre Ws
  let select := optionElimWithInput
    (body := fun (p : Table × Option Reading) w => match p.1.2.1 with
      | [] => some w
      | r::tail => (modes.find? (acceptsPivot p.1 r tail w)).map fun a => (r,a)::w)
    (snd T O) (const none) (restore_body_poly.comp (q.fst'.prod w))
  apply select.of_enc_eq
  intro p
  unfold restore
  cases p.2 <;> rfl

private theorem restore_growth (t : Table) (w : Option Reading) :
    (O (restore t w)).length ≤ (O w).length + (4*(T t).length + 8) := by
  cases w with
  | none => simp [restore]
  | some list =>
    cases shape : t.2.1 with
    | nil =>
      simp only [restore,Option.bind_some,shape]
      omega
    | cons r tail =>
      have seen : r ∈ t.2.1 := by rw [shape]; exact List.mem_cons_self
      have key : (N r).length ≤ (T t).length :=
        (length_le_encList_of_mem N seen).trans
          ((length_le_encPair_left Ns Cs t.2).trans (length_le_encPair_right B (encPair Ns Cs) t))
      simp only [restore,Option.bind_some,shape]
      cases test : modes.find? (acceptsPivot t r tail list) with
      | none =>
        change ((encOption Ws) (Option.map _ none)).length ≤ _
        simp only [Option.map_none,encOption_none,encOption_some,List.length_cons,List.length_nil]
        omega
      | some a =>
        have bits : (M a).length < 3 := by
          simpa only [Nat.card_fin] using length_encFinEnum_lt a
        simp only [T,length_encPair] at key
        simp only [Option.map_some,O,encOption_some,List.length_cons,Ws,encList_cons,List.length_append,length_frame,W,length_encPair]
        omega

private theorem replay_poly :
    ComputableInPolyTime (fun ts : List Table => ts.foldl (fun prior frame => restore frame prior) (some [])) Tape O := by
  apply foldlWithInput_of_bounded_growth (list := id)
    (step := fun (_ : List Table) prior frame => restore frame prior) (const (some []))
  · let arg := encPair Tape O
    let reverse := (snd arg T).prod (fst arg T).snd'
    exact ⟨id',restore_poly.comp reverse,inferInstance,inferInstance⟩
  · refine ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 8),?_⟩
    intro ts w q inList
    have bits : (T q).length ≤ (Tape ts).length := length_le_encList_of_mem T inList
    have growth : ((encOption Ws) (restore q w)).length ≤ ((encOption Ws) w).length + (4*(T q).length+8) :=
      restore_growth q w
    exact growth.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4 bits) 8) _)

attribute [local irreducible] packed restore in
theorem solve_table_poly : ComputableInPolyTime solveTable T O :=
  (packed_poly.fst'.fst').ite (replay_poly.comp packed_poly.snd') (const none)

#print axioms drop_poly
#print axioms packed_poly
#print axioms restore_poly
#print axioms solve_table_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
