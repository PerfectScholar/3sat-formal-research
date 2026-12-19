
import ResidualAffineDenialOrbitPeriodQuotient
import ResidualAffineDenialOrbitCellsNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

abbrev encTable := encPair encSystem (encList encBits)

private abbrev E := encEqn
private abbrev G := encSystem
private abbrev W := encBits
private abbrev WL := encList W
private abbrev T := encTable
private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev UL := encList U
private abbrev Ch := encPair W U
private abbrev O := encOption Ch

private theorem bit_poly : ComputableInPolyTime (fun p : Word × Nat => bit p.1 p.2) (encPair W U) B :=
  bitsGetDWithInput (fst W U) (snd W U) false

private theorem stable_poly :
    ComputableInPolyTime (fun p : List Word × Word => stable p.1 p.2) (encPair WL W) B := by
  let p := fst (encPair WL W) W
  let w := snd (encPair WL W) W
  let moved := Cells.addWord_poly.comp (w.prod p.snd')
  exact allWithInput (test := fun (x : List Word × Word) w => x.1.contains (addWord w x.2))
    (fst WL W) (contains p.fst' moved)

attribute [local irreducible] stable bit in
private theorem offer_poly : ComputableInPolyTime (fun p : Table × Word => offer p.1 p.2) (encPair T W) O := by
  let P := encPair T W
  let ref := (headD (encA := W) []).comp (fst T W).snd'
  let v := Cells.addWord_poly.comp ((snd T W).prod ref)
  let snapshot := (id' (encIn := P)).prod v
  let S := encPair P W
  let ws := (fst P W).fst'.snd'
  let widths := (length_list E).comp (fst P W).fst'.fst'
  let valid := stable_poly.comp (ws.prod (snd P W))
  let chosen := findWithInput (test := fun (ctx : (Table × Word) × Word) k => bit ctx.2 k)
    (unary_range' widths) (bit_poly.comp ((fst S U).snd'.prod (snd S U)))
  let out := optionMapWithInput (f := fun (x : (Table × Word) × Word) i => (x.2,i))
    chosen ((fst S U).snd'.prod (snd S U))
  exact (valid.ite out (const none)).comp snapshot

attribute [local irreducible] offer in
private theorem pick_poly : ComputableInPolyTime pick T O :=
  findSome_poly (offer := fun t w => offer t w) (snd G WL) offer_poly

private theorem coords_poly :
    ComputableInPolyTime (fun p : Nat × Nat => coords p.1 p.2) (encPair U U) UL :=
  filterWithInput (test := fun (p : Nat × Nat) i => i != p.2)
    (unary_range' (fst U U)) (bool_not.comp (beq (snd (encPair U U) U) (fst (encPair U U) U).snd'))

private theorem low_poly :
    ComputableInPolyTime (fun p : List Word × Nat => low p.1 p.2) (encPair WL U) WL := by
  let C := encPair WL U
  let row := snd C W
  let k := (fst C W).snd'
  exact filterWithInput (test := fun (p : List Word × Nat) w => !bit w p.2) (fst WL U)
    (bool_not.comp (bit_poly.comp (row.prod k)))

private theorem cutWord_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Word => cutWord p.1.1 p.1.2 p.2)
      (encPair (encPair U U) W) W := by
  let C := encPair (encPair U U) W
  let input := coords_poly.comp (fst (encPair U U) W)
  exact mapToBitsWithInput (f := fun (p : (Nat × Nat) × Word) i => bit p.2 i) input
    (bit_poly.comp ((fst C U).snd'.prod (snd C U)))

private theorem cutRow_poly :
    ComputableInPolyTime (fun p : (Equations × Choice) × Nat => cutRow p.1.1 p.1.2 p.2)
      (encPair (encPair G Ch) U) E := by
  let ctx := fst (encPair G Ch) U
  let i := snd (encPair G Ch) U
  let key := ctx.fst'
  let pivot := listGetDWithInput key ctx.snd'.snd' (⟨[],false⟩ : Eqn)
  let curr := listGetDWithInput key i (⟨[],false⟩ : Eqn)
  let bits := bit_poly.comp (ctx.snd'.fst'.prod i)
  let vars := listAppend' (encAffineEquation_vars_polyTime N curr) (encAffineEquation_vars_polyTime N pivot)
  exact bits.ite (encAffineEquation_mk_polyTime N vars (const false)) curr

attribute [local irreducible] coords low cutRow cutWord in
private theorem reduce_poly :
    ComputableInPolyTime (fun p : Table × Choice => reduce p.1 p.2) (encPair T Ch) T := by
  let C := encPair T Ch
  let t := fst T Ch
  let sel := snd T Ch
  let n := (length_list E).comp t.fst'
  let width := n.prod sel.snd'
  let axes := coords_poly.comp width
  let src := fst C U
  let p := (src.fst'.fst'.prod src.snd').prod (snd C U)
  let key := mapWithInput (f := fun (p : Table × Choice) i => cutRow p.1.1 p.2 i) axes (cutRow_poly.comp p)
  let filtered := low_poly.comp (t.snd'.prod sel.snd')
  let projected := mapWithInput (f := fun (p : Table × Choice) w =>
      cutWord p.1.1.length p.2.2 w) filtered
    (cutWord_poly.comp ((width.comp (fst C W)).prod (snd C W)))
  exact key.prod projected

attribute [local irreducible] pick reduce in
theorem step_poly : ComputableInPolyTime step T T := by
  let p := optionElimWithInput (body := fun t k => reduce t k) pick_poly id' reduce_poly
  exact p.of_enc_eq fun t => by unfold step; cases pick t <;> rfl

private theorem wordLength_poly : ComputableInPolyTime (List.length (α := Bool)) W U :=
  (length_list B).comp bitsToList

theorem tidy_poly : ComputableInPolyTime tidy T T := by
  let base := fst G WL
  let current := (length_list E).comp (fst T W).fst'
  let candidate := wordLength_poly.comp (snd T W)
  let words := filterWithInput (test := fun (t : Table) w => w.length == t.1.length)
    (snd G WL) (beq candidate current)
  exact base.prod ((AutarkyProfile.dedup_poly W).comp words)

private def varsBits (e : Eqn) : Nat := ((encList N) e.vars).length

private theorem varsBits_append (e f : Eqn) :
    varsBits ⟨e.vars ++ f.vars,false⟩ = varsBits e + varsBits f := by
  simp [varsBits,length_encList]

private theorem varsBits_le (e : Eqn) : varsBits e ≤ (E e).length := by
  simpa [varsBits,E,encEqn,encAffineEquation_apply] using
    length_le_encPair_left (encList N) B (e.vars,e.rhs)

private theorem eqnBits (e : Eqn) : (E e).length = 2 * varsBits e + 2 := by
  cases b : e.rhs <;> simp [E,encEqn,encAffineEquation_apply,encPair_apply,varsBits,length_frame,b]

private def Bound (n : Nat) (t : Table) : Prop :=
  Good t ∧ t.1.length ≤ n ∧ t.2.length ≤ n ∧
    ∀ e ∈ t.1, varsBits e * max 1 t.2.length ≤ n*(n+1)

private theorem tidy_bound (t : Table) : Bound (T t).length (tidy t) := by
  let n := (T t).length
  have keyEnc : (G t.1).length ≤ n := length_le_encPair_left G WL t
  have wordEnc : (WL t.2).length ≤ n := length_le_encPair_right G WL t
  have kb : t.1.length ≤ n := (length_le_length_encList E _).trans keyEnc
  have wb : t.2.length ≤ n := (length_le_length_encList W _).trans wordEnc
  have less : (tidy t).2.length ≤ t.2.length :=
    ((List.dedup_sublist _).trans List.filter_sublist).length_le
  refine ⟨tidy_good t,kb,less.trans wb,?_⟩
  intro e he
  have eb := (varsBits_le e).trans ((length_le_encList_of_mem E he).trans keyEnc)
  have nb : max 1 (tidy t).2.length ≤ n+1 := max_le (by omega) (by omega)
  exact Nat.mul_le_mul eb nb

private theorem step_bound {n : Nat} {t : Table} (bounds : Bound n t) : Bound n (step t) := by
  obtain ⟨good,keys,words,bits⟩ := bounds
  cases got : pick t with
  | none =>
    simp only [step,got,Option.elim_none]
    exact ⟨good,keys,words,bits⟩
  | some p =>
    have shrink := reduce_width_lt good got
    have half := half_words good got
    have lenOld : 0 < t.2.length := by
      obtain ⟨pre,w,post,showing,_,_⟩ := List.findSome?_eq_some_iff.mp got
      rw [showing]
      simp
    have lenNew : 0 < (reduce t p).2.length := by omega
    have hk := (pick_spec good got).2.1
    have keyOK (i : Nat) (hi : i < t.1.length) :
        varsBits (rowAt t.1 i) * (2 * (reduce t p).2.length) ≤ n*(n+1) := by
      have e : rowAt t.1 i = t.1[i] := by simp [rowAt,List.getD_eq_getElem?_getD,hi]
      rw [e,half]
      exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans (bits _ (List.getElem_mem hi))
    simp only [step,got,Option.elim_some]
    refine ⟨reduce_good good,shrink.le.trans keys,(by omega),?_⟩
    intro e used
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp used
    have hi : i < t.1.length := by simpa only [coords,List.mem_filter,List.mem_range] using
      (List.mem_filter.mp inside).1
    rw [max_eq_right (by omega : 1 ≤ (reduce t p).2.length)]
    by_cases both : bit p.1 i = true
    · simp only [cutRow,both,ite_true,varsBits_append,Nat.add_mul]
      have right := keyOK p.2 hk
      have left := keyOK i hi
      rw [Nat.mul_comm 2 _,← Nat.mul_assoc,Nat.mul_comm _ 2] at right left
      omega
    · simp only [cutRow,both]
      exact (Nat.mul_le_mul_left _ (by omega)).trans (keyOK i hi)

private theorem map_sum_bound {A : Type} (f : A → Nat) (xs : List A) (b : Nat)
    (bound : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x List.mem_cons_self
    have hs := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem encoding_bound {n : Nat} {t : Table} (m : Bound n t) :
    (T t).length ≤ 4*n*(2*n*(n+1)+3) + n*(2*n+1)+1 := by
  obtain ⟨good,keys,words,payload⟩ := m
  have keyBits : (G t.1).length ≤ n*(4*(n*(n+1))+5) := by
    change (encList E t.1).length ≤ _
    rw [length_encList]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ keys)
    apply map_sum_bound
    intro e he
    rw [eqnBits]
    have edge := (Nat.le_mul_of_pos_right (varsBits e) (show 0 < max 1 t.2.length by omega)).trans (payload e he)
    omega
  have wordBits : (WL t.2).length ≤ n*(2*n+1) := by
    rw [length_encList]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ words)
    apply map_sum_bound
    intro w hw
    have h := good.2 _ hw
    change 2*w.length+1 ≤ _
    omega
  change (encPair G WL t).length ≤ _
  rw [encPair_apply,List.length_append,length_frame]
  nlinarith

attribute [local irreducible] tidy step in
theorem compress_poly : ComputableInPolyTime compress T T := by
  let count := (length_list E).comp (fst G WL)
  have bound : Cslib.PolynomiallyBounded (fun n : Nat => 4*n*(2*n*(n+1)+3)+n*(2*n+1)+1) := by fun_prop
  exact (iterate_spec count tidy_poly step_poly (fun t _ s => Bound (T t).length s)
    tidy_bound (fun _ _ _ _ inv => step_bound inv)
    (PolyBounded.of_polynomiallyBounded (fun t : Table => (T t).length) bound)
    (fun _ _ _ _ inv => encoding_bound inv)).1

#print axioms step_poly
#print axioms compress_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient
