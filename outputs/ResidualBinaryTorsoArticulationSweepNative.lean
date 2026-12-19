import ResidualBinaryTorsoArticulationSweep

namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (localRows outsideRows mem_local touches)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev ES := encList (encPair (encList encNat) (encPair B B))
private abbrev Q := encPair C N
private abbrev E := encPair N ES
private abbrev S := encPair B C

set_option maxHeartbeats 1800000

private theorem partition (f : CNF Nat) (ns : List Nat) :
    (localRows f ns ++ outsideRows f ns).Perm f :=
  List.filter_append_perm (touches ns) f

private theorem perm_bits {f g : CNF Nat} (h : f.Perm g) : (C f).length = (C g).length := by
  change ((encList R) f).length = ((encList R) g).length
  rw [length_encList,length_encList]
  exact (h.map _).sum_eq

private theorem append_bits (f g : CNF Nat) : (C (f ++ g)).length = (C f).length + (C g).length := by
  change ((encList R) (f ++ g)).length = ((encList R) f).length + ((encList R) g).length
  rw [encList_append,List.length_append]

private theorem one_bits {A : Type} (enc : A ↪ List Bool) (a : A) :
    (encList enc [a]).length = 2*(enc a).length+1 := by
  simp [encList_cons,length_frame]

private theorem spend {f front : CNF Nat} {ns : List Nat}
    (h : (C front).length ≤ (C (localRows f ns)).length) :
    (C (front ++ outsideRows f ns)).length ≤ (C f).length := by
  calc
    _ = (C front).length + (C (outsideRows f ns)).length := append_bits ..
    _ ≤ (C (localRows f ns)).length + (C (outsideRows f ns)).length := Nat.add_le_add_right h _
    _ = (C (localRows f ns ++ outsideRows f ns)).length := (append_bits ..).symm
    _ = (C f).length := perm_bits (partition f ns)

private theorem charge_unit {q : Query} {ps : List Entry} (ok : ValidEntries q ps) (b : Bool)
    (allow : ps.all (fun p => admitsValue p b) = true)
    (deny : ps.all (fun p => admitsValue p (!b)) = false) :
    (C [[(q.2,b)]]).length ≤ (C (localRows q.1 (removed ps))).length := by
  obtain ⟨p,hp,denied⟩ := List.all_eq_false.mp deny
  have allowed := List.all_eq_true.mp allow p hp
  obtain ⟨a,ma,_⟩ := ((ok p hp).2 b).mp allowed
  have root : q.2 ∈ (localRows q.1 p.1).vars := by
    by_contra off
    let w := Function.update a q.2 (!b)
    have same : (localRows q.1 p.1).eval w = (localRows q.1 p.1).eval a := by
      apply CNF.eval_congr
      intro v hv
      have ne : v ≠ q.2 := fun h => off (h ▸ hv)
      simp [w,Function.update_of_ne ne]
    exact denied (((ok p hp).2 (!b)).mpr ⟨w,same.trans ma,by simp [w]⟩)
  obtain ⟨r,hr,t,hit⟩ := CNF.mem_vars.mp root
  obtain ⟨fromF,l,hl,near⟩ := mem_local.mp hr
  have within : l.1 ∈ removed ps := List.mem_flatten.mpr ⟨p.1,List.mem_map_of_mem hp,near⟩
  have paid : r ∈ localRows q.1 (removed ps) := mem_local.mpr ⟨fromF,l,hl,within⟩
  have rowSub := length_encList_sublist L (List.singleton_sublist.mpr hit)
  have sameBit : (L (q.2,b)).length = (L (q.2,t)).length := by
    change (encPair N B (q.2,b)).length = (encPair N B (q.2,t)).length
    simp
  have short : (R [(q.2,b)]).length ≤ (R r).length := by
    change ((encList L) [(q.2,b)]).length ≤ ((encList L) r).length
    rw [one_bits,sameBit,← one_bits]
    exact rowSub
  have archived := length_encList_sublist R (List.singleton_sublist.mpr paid)
  change ((encList R) [[(q.2,b)]]).length ≤ ((encList R) (localRows q.1 (removed ps))).length
  have front : ((encList R) [[(q.2,b)]]).length ≤ ((encList R) [r]).length := by
    rw [one_bits R [(q.2,b)],one_bits R r]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 short) 1
  exact front.trans archived

theorem contract_bits (q : Query) : (C (contract q)).length ≤ (C q.1).length := by
  let ps := selected q
  let ns := removed ps
  change (C (boundaryRows q.2 (ps.all (·.2.1)) (ps.all (·.2.2)) ++ outsideRows q.1 ns)).length ≤ _
  apply spend
  cases zero : ps.all (·.2.1) <;> cases one : ps.all (·.2.2)
  · have already : (localRows q.1 ns).length + (outsideRows q.1 ns).length = q.1.length := by
      simpa only [List.length_append] using (partition q.1 ns).length_eq
    have nonempty : localRows q.1 ns ≠ [] := by
      intro h
      have counted := contract_rows q
      change (boundaryRows q.2 (ps.all (·.2.1)) (ps.all (·.2.2)) ++ outsideRows q.1 ns).length ≤
        q.1.length at counted
      have eq : (outsideRows q.1 ns).length = q.1.length := by simpa [h] using already
      simp only [zero,one,boundaryRows,ite_false,Bool.false_eq_true,List.length_append,
        List.length_singleton] at counted
      omega
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have saved := length_encList_sublist R (List.singleton_sublist.mpr used)
    change (C [[]]).length ≤ _
    exact (show (C [[]]).length ≤ (C [r]).length from by
      change ((encList R) [[]]).length ≤ ((encList R) [r]).length
      rw [one_bits,one_bits]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.zero_le _)) _).trans saved
  · exact charge_unit (selected_valid q) true (by simpa [admitsValue] using one)
      (by simpa [admitsValue] using zero)
  · exact charge_unit (selected_valid q) false (by simpa [admitsValue] using zero)
      (by simpa [admitsValue] using one)
  · exact Nat.zero_le _

theorem step_bits (f : CNF Nat) : (C (step f)).length ≤ (C f).length := by
  cases h : pick f with
  | none => rw [step_fixed h]
  | some p => rw [step_of_pick h]; exact contract_bits (f,p.1)

theorem tick_bits (s : State) : (S (tick s)).length ≤ (S s).length := by
  rcases s with ⟨done,f⟩
  cases done with
  | true => exact le_rfl
  | false =>
    have eq := congrArg (fun g : CNF Nat => (C g).length) (tick_step (false,f) (by simp))
    have le := step_bits f
    simpa only [S,length_encPair,encBool_apply,List.length_singleton,eq] using
      Nat.add_le_add_left le 3

theorem run_bits (f : CNF Nat) : (C (run f)).length ≤ (C f).length := by
  have every (k : Nat) : (C (step^[k] f)).length ≤ (C f).length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step_bits _).trans ih
  simpa only [run_projection] using every f.distinctVars.length

theorem offer_poly :
    ComputableInPolyTime (fun q : Query => offer q.1 q.2) Q (encOption E) := by
  let answer := (snd C N).prod selected_poly
  let empt := (listIsEmpty' (encPair (encList N) (encPair B B))).comp selected_poly
  exact empt.ite (const none) ((optionSome E).comp answer)

private theorem priority_poly :
    ComputableInPolyTime (fun q : Query => priority q.1 q.2) Q encUnary := by
  let key := cons' (snd C N) (const ([] : List Nat))
  exact (length_list R).comp (TwoTerminal.localRows_poly.comp ((fst C N).prod key))

theorem candidates_poly : ComputableInPolyTime candidates C (encList N) := by
  let left := fst Q N
  let first := priority_poly.comp left
  let second := priority_poly.comp (left.fst'.prod (snd Q N))
  exact insertionSortWithInput (r := fun f a b => priority f b ≤ priority f a)
    (CNF.computableInPolyTime_distinctVars N) (unary_le' second first)

private theorem find_bind {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem pick_poly : ComputableInPolyTime pick C (encOption E) := by
  have tryOne := findWithInput (test := fun f v => (offer f v).isSome)
    candidates_poly (optionIsSome offer_poly)
  have got := optionElimWithInput (body := offer) tryOne (const none) offer_poly
  apply got.of_enc_eq
  intro f
  rw [pick,← find_bind]
  cases ((candidates f).find? (fun v => (offer f v).isSome)) <;> rfl

attribute [local irreducible] replace pick ComputableInPolyTime encPair encList in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let f := snd B C
  let p := snd S E
  let pair := ((f.comp (fst S E)).prod p.fst').prod p.snd'
  have change := (const false (encOut := B)).prod (replace_poly.comp pair)
  have work := optionElimWithInput
    (body := fun (s : State) (chosen : Selection) => (false,replace ((s.2,chosen.1),chosen.2)))
    (pick_poly.comp f) ((const true (encOut := B)).prod f) change
  exact (fst B C).ite id' work

theorem run_poly : ComputableInPolyTime run C C := by
  let n := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have follow := iterate_of_bounded_growth (encIn := C) (encState := S)
    n ((const false (encOut := B)).prod (id' (encIn := C)))
    tick_poly (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact follow.snd'

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep
