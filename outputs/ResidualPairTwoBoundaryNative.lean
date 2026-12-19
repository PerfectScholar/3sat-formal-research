import ResidualPairTwoBoundarySweep
import ResidualPairOneBoundaryNative

namespace CanonicalResidual.PairProjection.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OneBoundary (boundary_poly pairs_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev I := encInput
private abbrev E := encPair N N
private abbrev T := encPair B (encPair B (encPair B B))
private abbrev Names := encList N
private abbrev OF := encOption F

private theorem evalPoint_poly (x y : Bool) :
    ComputableInPolyTime (fun q : CNF Nat × Ends => q.1.eval (point q.2 x y)) (encPair F E) B := by
  let base := encPair F E
  let inner := encPair base R
  let e := (fst inner L).fst'.snd'
  let l := snd inner L
  let value := (beq l.fst' e.fst').ite (const x) (bool_and' (beq l.fst' e.snd') (const y))
  have check : ComputableInPolyTime (fun q : (CNF Nat × Ends) × Clause Nat => q.2.eval (point q.1.2 x y))
      inner B :=
    anyWithInput (test := fun (q : (CNF Nat × Ends) × Clause Nat) (l : Literal Nat) =>
      l.eval (point q.1.2 x y))
      (snd base R) (beq value l.snd')
  exact allWithInput (test := fun (q : CNF Nat × Ends) (c : Clause Nat) => c.eval (point q.2 x y))
    (fst F E) check

private theorem table_poly : ComputableInPolyTime (fun q : Input × Ends => table q.1 q.2) (encPair I E) T := by
  let test (x y : Bool) :=
    let pass (a b : Bool) :=
      (evalPoint_poly x y).comp (((phase_poly a b).comp (fst I E)).prod (snd I E))
    bool_or' (bool_or' (pass false false) (pass false true)) (bool_or' (pass true false) (pass true true))
  exact (test false false).prod ((test false true).prod ((test true false).prod (test true true)))

theorem emit_poly : ComputableInPolyTime (fun q : Ends × Table => emit q.1 q.2) (encPair E T) F := by
  let e := fst E T
  let flags := snd E T
  let lit {name : Ends × Table → Nat} (v : ComputableInPolyTime name (encPair E T) N) (s : Bool) :=
    v.prod (const (encOut := B) s)
  let u {name : Ends × Table → Nat} (v : ComputableInPolyTime name (encPair E T) N) (s : Bool) :=
    cons' (lit v s) (const (encOut := R) [])
  let left := u e.fst'
  let right := u e.snd'
  let r a b := cons' (lit e.fst' a) (right b)
  let one {cl : Ends × Table → Clause Nat} (c : ComputableInPolyTime cl (encPair E T) R) :=
    cons' c (const (encOut := F) [])
  let two {cl dr : Ends × Table → Clause Nat}
      (c : ComputableInPolyTime cl (encPair E T) R) (d : ComputableInPolyTime dr (encPair E T) R) :=
    cons' c (one d)
  let ff := flags.fst'
  let ft := flags.snd'.fst'
  let tf := flags.snd'.snd'.fst'
  let tt := flags.snd'.snd'.snd'
  let run := ff.ite
    (ft.ite
      (tf.ite (tt.ite (const []) (one (r false false))) (tt.ite (one (r false true)) (one (left false))))
      (tf.ite (tt.ite (one (r true false)) (one (right false)))
        (tt.ite (two (r true false) (r false true)) (two (left false) (right false)))))
    (ft.ite
      (tf.ite (tt.ite (one (r true true)) (two (r true true) (r false false)))
        (tt.ite (one (right true)) (two (left false) (right true))))
      (tf.ite (tt.ite (one (left true)) (two (left true) (right false)))
        (tt.ite (two (left true) (right true)) (const [[]]))))
  exact run.of_enc_eq (fun q => by
    obtain ⟨e,a,b,c,d⟩ := q
    cases a <;> cases b <;> cases c <;> cases d <;> rfl)

theorem summaryOn_poly :
    ComputableInPolyTime (fun q : Input × List Nat => summaryOn q.1 q.2) (encPair I Names) OF := by
  let p := fst I Names
  let outer := snd I Names
  let size := (length_list N).comp outer
  let two := beq size (const (encOut := encUnary) 2)
  let nth (i : Nat) := listGetD_binary (encA := N) 0 outer (const i)
  let ends := (nth 0).prod (nth 1)
  let result := (optionSome F).comp (emit_poly.comp (ends.prod (table_poly.comp (p.prod ends))))
  let machine := two.ite result OneBoundary.summaryOn_poly
  exact machine.of_enc_eq (fun q => by
    obtain ⟨base,outer⟩ := q
    rcases outer with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩ <;> rfl)

theorem summary_poly : ComputableInPolyTime summary I OF :=
  summaryOn_poly.comp (id'.prod boundary_poly)

theorem contract_poly : ComputableInPolyTime contract I OF :=
  optionMapWithInput (f := fun p out => outsideRows p ++ out) summary_poly
    (listAppend' (outsideRows_poly.comp (fst I F)) (snd I F))

theorem next_poly : ComputableInPolyTime next F OF :=
  findSome_poly (offer := fun f p => contract (f,p)) pairs_poly contract_poly

theorem step_poly : ComputableInPolyTime step F F := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) (out : CNF Nat) => out)
    next_poly id' (snd F F)
  exact run.of_enc_eq (fun f => by cases h : next f <;> simp [step,h])

private abbrev growth (f : CNF Nat) : Nat := 32 * (F f).length + 42

private theorem summary_length {p : Input} {out : CNF Nat} (found : summary p = some out) :
    out.length ≤ 2 := by
  rcases h : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · have old : OneBoundary.summary p = some out := by
      simpa [summary,summaryOn,OneBoundary.summary,h] using found
    rcases OneBoundary.summary_shape old with rfl | rfl | ⟨_,_,_,rfl⟩ <;> simp
  · have old : OneBoundary.summary p = some out := by
      simpa [summary,summaryOn,OneBoundary.summary,h] using found
    rcases OneBoundary.summary_shape old with rfl | rfl | ⟨_,_,_,rfl⟩ <;> simp
  · simp only [summary,h,summaryOn,Option.some.injEq] at found
    rw [← found]
    exact emit_length _ _
  · simp [summary,summaryOn,OneBoundary.summaryOn,h] at found

private theorem summary_bits {original : CNF Nat} {p : Input} {out : CNF Nat}
    (found : summary p = some out) (active : p.1.distinctVars ⊆ original.distinctVars) :
    (F out).length ≤ growth original := by
  have limit (c : Clause Nat) (hc : c ∈ out) :
      (R c).length ≤ 2 * (4 * (F original).length + 5) := by
    have lit (l : Literal Nat) (hl : l ∈ c) : (L l).length ≤ 2 * (F original).length + 2 := by
      obtain ⟨v,s⟩ := l
      have vOut : v ∈ out.vars := CNF.mem_vars.mpr ⟨c,hc,s,hl⟩
      have vLocal := (OneBoundary.mem_boundary.mp (summary_names found vOut)).1
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp vLocal
      have vCurrent : v ∈ p.1.vars := CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hb⟩
      have vOriginal := CNF.mem_distinctVars.mp (active (CNF.mem_distinctVars.mpr vCurrent))
      obtain ⟨d,hd,t,ht⟩ := CNF.mem_vars.mp vOriginal
      have size : (N v).length ≤ (F original).length := calc
        _ ≤ (L (v,t)).length := length_le_encPair_left N B _
        _ ≤ (R d).length := SizedListEncoding.length_elem_le d _ ht
        _ ≤ (F original).length := SizedListEncoding.length_elem_le (encL := encList R) original d hd
      change (encPair N B (v,s)).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have bound := length_encList_le L c lit
    have count := Nat.mul_le_mul_right (4 * (F original).length + 5) (summary_row_width found hc)
    rw [show 2 * (2 * (F original).length + 2) + 1 = 4 * (F original).length + 5 by omega] at bound
    exact bound.trans count
  have bound := length_encList_le R out limit
  have count := Nat.mul_le_mul_right (2 * (2 * (4 * (F original).length + 5)) + 1) (summary_length found)
  exact bound.trans (count.trans_eq (by simp [growth]; omega))

theorem step_bits {original f : CNF Nat} (active : f.distinctVars ⊆ original.distinctVars) :
    (F (step f)).length ≤ (F f).length + growth original := by
  cases h : next f with
  | none => simp [step,h]
  | some out =>
    obtain ⟨p,_,found⟩ := next_some h
    obtain ⟨reduced,checked,rfl⟩ := Option.map_eq_some_iff.mp found
    have old : (F (outsideRows (f,p))).length ≤ (F f).length :=
      length_encList_sublist R List.filter_sublist
    have add := summary_bits checked active
    simpa only [step,h,Option.getD_some,encCNF,encList_append,List.length_append] using
      Nat.add_le_add old add

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have grows : PolyBounded (fun f : CNF Nat => (F f).length) growth :=
    ((PolyBounded.const 32).mul .self).add (.const 42)
  exact (iterate_spec count id' step_poly
    (fun f i g => g.distinctVars ⊆ f.distinctVars ∧ (F g).length ≤ (F f).length + i * growth f)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun f i g _ h => ⟨fun _ v => h.1 (step_vars g v),by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (step_bits h.1).trans (Nat.add_le_add_right h.2 (growth f))⟩)
    (PolyBounded.self.add (count.polyBounded.mul grows))
    (fun _ _ _ hi h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1

end CanonicalResidual.PairProjection.TwoBoundary
