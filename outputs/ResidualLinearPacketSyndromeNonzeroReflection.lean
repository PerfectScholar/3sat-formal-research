import AffineConditionalSyndromeNonzeroReflection
import ResidualLinearPacketSyndromePositiveTarget

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open SpanQuotient NonzeroReflection

set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

private theorem projected_left_uniform (m : Nat) (code : Program) (ps : List DensePair.Pair) :
    ∀ p ∈ PairClosure.projectPairs m code ps, p.1.Nodup ∧ ∀ v ∈ p.1, v.length = m := by
  intro p used
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
  refine ⟨List.nodup_eraseDupsBy_eq _,?_⟩
  intro v hv
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp hv)
  exact apply_length m code w

theorem closed_left_uniform (q : Mixed) :
    let out := PairClosure.close q
    ∀ p ∈ out.2.1, p.1.Nodup ∧ ∀ v ∈ p.1, v.length = out.1.length := by
  have loop (n : Nat) :
      let out := (PairClosure.step^[n]) (PairClosure.regularize q)
      ∀ p ∈ out.2.1, p.1.Nodup ∧ ∀ v ∈ p.1, v.length = out.1.length := by
    induction n with
    | zero => exact projected_left_uniform _ _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply',PairClosure.step]
      split
      · exact ih
      · let out := (PairClosure.step^[n]) (PairClosure.regularize q)
        change ∀ p ∈ (PairClosure.projectRound out).2.1,
          p.1.Nodup ∧ ∀ v ∈ p.1, v.length = (PairClosure.projectRound out).1.length
        have width : (SpanQuotient.prepare out).1.length = out.1.length := apply_length ..
        simpa only [PairClosure.projectRound,width] using
          projected_left_uniform out.1.length (loadProjection out) (PairClosure.rejected out)
  exact loop _

private theorem reflected_pair (ms : Menus) {p : DensePair.Pair}
    (used : p ∈ (PairClosure.close (Closure.staged ms)).2.1) :
    let t := (PairClosure.close (Closure.staged ms)).1
    ∃ a b : BitString t.length, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ((reflectRow t.length p.1).map (ofList t.length)).Perm [a+b,b,a] ∧
      (reflectRow t.length p.2).map (ofList t.length) = [0] := by
  let out := PairClosure.close (Closure.staged ms)
  let t := out.1
  have shape := (Closure.closed_menuShape ms).2 p used
  change p.1.length ≤ 3 ∧ zeroWord t ∈ p.1 ∧ p.2 = [zeroWord t] at shape
  have quiet := (PairClosure.quiet_iff out).mp (PairClosure.close_quiet _) p used
  have uniform := closed_left_uniform (Closure.staged ms) p used
  have enough : 3 ≤ p.1.length := by
    by_contra! short
    have upper : p.1.length ≤ 2 := by omega
    have nonempty : p.1 ≠ [] := by
      intro empty
      simpa only [empty,List.not_mem_nil] using shape.2.1
    have dense := DensePair.dense_short_neutral t.length nonempty upper (zeroWord t)
    have pairEq : p = (p.1,[zeroWord t]) := Prod.ext rfl shape.2.2
    rw [← pairEq,quiet] at dense
    contradiction
  have order := List.perm_cons_erase shape.2.1
  have two : (p.1.erase (zeroWord t)).length = 2 := by
    have count := order.length_eq
    simp only [List.length_cons] at count
    have upper := shape.1
    omega
  obtain ⟨u,v,tail⟩ := List.length_eq_two.mp two
  rw [tail] at order
  have uniq := order.nodup uniform.1
  have present (w : Bits) (hw : w ∈ [zeroWord t,u,v]) : w.length = t.length :=
    uniform.2 w (order.mem_iff.mpr hw)
  have same {x y : Bits} (hx : x ∈ [zeroWord t,u,v]) (hy : y ∈ [zeroWord t,u,v])
      (eq : ofList t.length x = ofList t.length y) : x = y :=
    (ofFn_ofList (present x hx)).symm.trans
      ((congrArg List.ofFn eq).trans (ofFn_ofList (present y hy)))
  let a := ofList t.length u
  let b := ofList t.length v
  have az : a ≠ 0 := by
    intro eq
    have raw : u = zeroWord t := same (by simp) (by simp) (eq.trans (read_zero t).symm)
    simp [raw] at uniq
  have bz : b ≠ 0 := by
    intro eq
    have raw : v = zeroWord t := same (by simp) (by simp) (eq.trans (read_zero t).symm)
    simp [raw] at uniq
  have ab : a ≠ b := by
    intro eq
    have raw : u = v := same (by simp) (by simp) eq
    simp [raw] at uniq
  have before : (p.1.map (ofList t.length)).Perm [0,a,b] := by
    simpa only [List.map_cons,List.map_nil,read_zero,a,b] using order.map (ofList t.length)
  have neutral : (reflectRow t.length p.2).map (ofList t.length) = [0] := by
    simp only [show p.2 = [zeroWord t] from shape.2.2,reflectRow,List.map_cons,List.map_nil,
      DensePair.xor_list_read,List.sum_cons,List.sum_nil,read_zero,zero_add]
  exact ⟨a,b,az,bz,ab,reflectRow_three before,neutral⟩

private theorem reflected_shape_of_pairs (out : Mixed) (empty : out.2.2 = [])
    (pairs : ∀ p ∈ out.2.1, ∃ a b : BitString out.1.length, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ((reflectRow out.1.length p.1).map (ofList out.1.length)).Perm [a+b,b,a] ∧
      (reflectRow out.1.length p.2).map (ofList out.1.length) = [0])
    {row : Options}
    (used : row ∈ (DensePair.unpack out.2.1 ++ out.2.2).map (reflectRow out.1.length)) :
    row.map (ofList out.1.length) = [0] ∨
      ∃ a b : BitString out.1.length, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (row.map (ofList out.1.length)).Perm [a+b,b,a] := by
  rw [empty,List.append_nil] at used
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,hp,side⟩ := List.mem_flatMap.mp hb
  obtain ⟨a,b,az,bz,ab,first,second⟩ := pairs p hp
  rcases List.mem_cons.mp side with rfl | rest
  · exact Or.inr ⟨a,b,az,bz,ab,first⟩
  · obtain rfl := List.mem_singleton.mp rest
    exact Or.inl second

def reflectCNF (f : CNF Nat) : Instance := reflect (Closure.closed (menusFor f))

theorem reflectCNF_poly : ComputableInPolyTime reflectCNF encCNF encInstance :=
  reflect_poly.comp (Closure.closed_poly.comp menusFor_poly)

theorem reflectCNF_exact (f : CNF Nat) : RePair.HasSum (reflectCNF f) ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact (reflect_exact (cnf_target_from_blocks f)).trans ((Closure.closed_exact nd).trans
    ((exists_congr fun bits => (learn_none nd bits).symm).trans (learnThreeSAT_exact f)))

theorem reflectCNF_zero (f : CNF Nat) :
    ofList (reflectCNF f).1.length (reflectCNF f).1 = 0 := by
  unfold reflectCNF reflect
  dsimp only
  rw [length_listXor,DensePair.xor_list_read]
  rfl

theorem reflectCNF_row_shape (f : CNF Nat) {row : Options} (used : row ∈ (reflectCNF f).2) :
    let m := (reflectCNF f).1.length
    row.map (ofList m) = [0] ∨
      ∃ a b : BitString m, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (row.map (ofList m)).Perm [a+b,b,a] := by
  dsimp only [reflectCNF,reflect,Closure.closed,PairClosure.asInstance] at used ⊢
  rw [length_listXor]
  exact reflected_shape_of_pairs (PairClosure.close (Closure.staged (menusFor f)))
    (Closure.closed_menuShape (menusFor f)).1
    (fun p hp => reflected_pair (menusFor f) (p := p) hp) used

attribute [local irreducible] reflectCNF in
theorem reflectCNF_restrict_three (f : CNF Nat) (others : Blocks) {row : Options}
    (used : row ∈ (reflectCNF f).2) (three : row.length = 3) :
    let n := (restrictRow (reflectCNF f).1 others row).length
    n = 0 ∨ n = 1 ∨ n = 3 := by
  rcases reflectCNF_row_shape f used with neutral | ⟨a,b,_,_,_,form⟩
  · have count : row.length = 1 := by
      have eq := congrArg List.length neutral
      simpa only [List.length_map,List.length_singleton] using eq
    omega
  · exact restrictRow_three_lengths (t := (reflectCNF f).1) (others := others) (reflectCNF_zero f) form

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
