import ResidualNAEQuadraticParityCoreSignedCliqueCharge
import ResidualNAEQuadraticParityCoreNative
import ResidualAutarkyProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Rs := encCapacities
private abbrev S := encAccount
private abbrev L := encPair N B
private abbrev Ls := encList L
private abbrev Ns := encList N

theorem scope_poly : ComputableInPolyTime scope Ps Ns := by
  let r := snd Ps P
  have emit := flatMapWithInput (f := fun (_ : List Pin) p=>[p.1.1,p.1.2])
    (id' (encIn := Ps)) (cons' r.fst'.fst' (cons' r.fst'.snd' (const [])))
  exact (AutarkyProfile.dedup_poly N).comp emit

theorem options_poly : ComputableInPolyTime options Ps Ls := by
  let v := snd Ps N
  exact flatMapWithInput (f := fun (_ : List Pin) n=>[(n,true),(n,false)])
    scope_poly (cons' (v.prod (const true)) (cons' (v.prod (const false)) (const [])))

theorem signed_pin_poly : ComputableInPolyTime (fun p : Vertex×Vertex=>signedPin p.1 p.2)
    (encPair L L) P := by
  let x := fst L L
  let y := snd L L
  exact (CliqueBalance.edge_poly.comp (x.fst'.prod y.fst')).prod (beq x.snd' y.snd')

theorem clique_pins_poly : ComputableInPolyTime cliquePins Ls Ps :=
  (map signed_pin_poly).comp (CliqueBalance.pairs_poly L)

private theorem grow_poly : ComputableInPolyTime
    (fun p : (List Pin×Vertices)×Vertex=>grow p.1.1 p.1.2 p.2)
    (encPair (encPair Ps Ls) L) Ls := by
  let X := encPair (encPair Ps Ls) L
  let ctx := fst (encPair Ps Ls) L
  let l := snd (encPair Ps Ls) L
  let names := (map (fst N B)).comp ctx.snd'
  have present := contains names l.fst'
  let a := fst X L
  let q := snd X L
  have good := allWithInput (test := fun (p : (List Pin×Vertices)×Vertex) q =>
    p.1.1.contains (signedPin p.2 q)) ctx.snd'
    (contains a.fst'.fst' (signed_pin_poly.comp (a.snd'.prod q)))
  exact present.ite ctx.snd' (good.ite (cons' l ctx.snd') ctx.snd')

theorem greedy_poly : ComputableInPolyTime (fun p : List Pin×Nat=>greedy p.1 p.2)
    (encPair Ps N) Ls := by
  let scan := options_poly.comp (fst Ps N)
  refine foldlWith_of_bounded_growth (step := grow) (fst Ps N) scan
    (cons' ((snd Ps N).prod (const true)) (const [])) grow_poly scan.polyBounded_length ?_
  intro p ls l used
  have single := list_encoding_le L (List.singleton_sublist.mpr used)
  simp only [encList_cons,encList_nil,List.length_append,List.length_nil,Nat.add_zero] at single
  unfold grow
  split
  · exact Nat.le_add_right ..
  · split
    · change (encList L (l::ls)).length ≤ (encList L ls).length + (encList L (options p.1)).length
      simp only [encList_cons,List.length_append]
      omega
    · exact Nat.le_add_right ..

private theorem ready_poly : ComputableInPolyTime (fun p : List Pin×Vertices=>ready p.1 p.2)
    (encPair Ps Ls) B := by
  let X := encPair Ps Ls
  let ps := fst Ps Ls
  let ls := snd Ps Ls
  let pins := clique_pins_poly.comp ls
  let large := binary_le' (const 4) ((length_list_binary L).comp ls)
  let unique := beq ((AutarkyProfile.dedup_poly P).comp pins) pins
  let covered := allWithInput (test := fun (p : List Pin×Vertices) q=>p.1.contains q)
    pins (contains (fst X P).fst' (snd X P))
  exact bool_and' (bool_and' large unique) covered

theorem choose_poly : ComputableInPolyTime choose Ps (encOption Ls) := by
  let candidates := mapWithInput (f := fun (ps : List Pin) r=>greedy ps r) scope_poly greedy_poly
  exact findWithInput (test := fun ps ls=>ready ps ls) candidates ready_poly

private theorem floor_poly : ComputableInPolyTime cliqueFloor N N := by
  let pred := binary_sub' id' (const 1)
  exact (binary_div' (binary_mul' pred pred) (const 4)).of_enc_eq (fun n=>by simp [cliqueFloor,pow_two])

theorem tick_poly : ComputableInPolyTime tick S S := by
  let ps := (map (fst P N)).comp (snd N Rs)
  let selected := choose_poly.comp ps
  let s := fst S Ls
  let ls := snd S Ls
  let pins := clique_pins_poly.comp ls
  let fee := pay_poly.comp (s.snd'.prod pins)
  let lower := floor_poly.comp ((length_list_binary L).comp ls)
  let residual := reduce_poly.comp ((pins.prod fee).prod s.snd')
  let body := (binary_add' s.fst' (binary_mul' fee lower)).prod residual
  have out := optionElimWithInput (body := fun (s : Account) ls =>
    (s.1+pay s.2 (cliquePins ls)*cliqueFloor ls.length,reduce s.2 (cliquePins ls) (pay s.2 (cliquePins ls))))
    selected ParityCore.tick_poly body
  exact out.of_enc_eq (fun s=>by cases h : choose (s.2.map Prod.fst) <;> simp [tick,h])

private theorem debit_encoding_le (ps : List Pin) (charge : Nat) (r : Capacity) :
    (encCapacity (debit ps charge r)).length ≤ (encCapacity r).length := by
  have le : (debit ps charge r).2 ≤ r.2 := by unfold debit; split <;> omega
  have len := nat_encoding_le le
  calc
    (encCapacity (debit ps charge r)).length =
        2*(encPin r.1).length+1+(encNat (debit ps charge r).2).length := length_encPair ..
    _ ≤ 2*(encPin r.1).length+1+(encNat r.2).length := by omega
    _ = (encCapacity r).length := (length_encPair ..).symm

private theorem reduce_encoding_le (ps : List Pin) (charge : Nat) (cs : Capacities) :
    (encCapacities (reduce cs ps charge)).length ≤ (encCapacities cs).length := by
  apply (list_encoding_le encCapacity List.filter_sublist).trans
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    rw [List.map_cons,length_encList,length_encList]
    simp only [List.map_cons,List.sum_cons]
    rw [← length_encList,← length_encList]
    have smaller := debit_encoding_le ps charge r
    change (encList encCapacity (cs.map (debit ps charge))).length ≤ (encList encCapacity cs).length at ih
    omega

theorem tick_encoding_le (s : Account) :
    (encCapacities (tick s).2).length ≤ (encCapacities s.2).length := by
  cases h : choose (s.2.map Prod.fst) with
  | none => simpa [tick,h] using ParityCore.tick_encoding_le s
  | some ls => simpa [tick,h] using reduce_encoding_le (cliquePins ls) (pay s.2 (cliquePins ls)) s.2

private theorem initial_mass (cs : Capacities) : (cs.map Prod.snd).sum ≤ 2^(2*(encCapacities cs).length+1) := by
  let n := (encCapacities cs).length
  have records : cs.length ≤ n :=
    SizedListEncoding.length_le (encA := encCapacity) (encL := encCapacities) cs
  have widths (r : Capacity) (h : r ∈ cs) : r.2 ≤ 2^n := by
    have item : (encCapacity r).length ≤ n := SizedListEncoding.length_elem_le cs r h
    have bits := (length_le_encPair_right encPin encNat r).trans item
    rw [length_encNat_eq_size] at bits
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) bits)
  have sum_le (xs : Capacities) (every : ∀ r ∈ xs, r.2 ≤ 2^n) :
      (xs.map Prod.snd).sum ≤ xs.length*2^n := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have head := every r List.mem_cons_self
      have tail := ih (fun r hr => every r (List.mem_cons_of_mem _ hr))
      omega
  calc
    (cs.map Prod.snd).sum ≤ cs.length*2^n := sum_le cs widths
    _ ≤ n*2^n := Nat.mul_le_mul_right _ records
    _ ≤ 2^(n+1)*2^n :=
      Nat.mul_le_mul_right _ ((Nat.le_succ n).trans Nat.lt_two_pow_self.le)
    _ = 2^(2*n+1) := by rw [← pow_add]; congr 1; omega

theorem storage_reachable (cs : Capacities) (i : Nat) :
    (encAccount (tick^[i] (0,cs))).length ≤ storageCap (encCapacities cs).length := by
  let s := tick^[i] (0,cs)
  let n := (encCapacities cs).length
  have preserved (j : Nat) :
      (encCapacities (tick^[j] (0,cs)).2).length ≤ n ∧
        (tick^[j] (0,cs)).1 + (((tick^[j] (0,cs)).2).map Prod.snd).sum ≤ (cs.map Prod.snd).sum := by
    induction j with
    | zero => simp [n]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(tick_encoding_le _).trans ih.1,(tick_total _).trans ih.2⟩
  have ⟨rows,total⟩ := preserved i
  have sameRows : (encCapacities s.2).length ≤ n := rows
  have bound : s.1 ≤ 2^(2*n+1) := (Nat.le_add_right ..).trans (total.trans (initial_mass cs))
  have strict : s.1 < 2^(2*n+2) := bound.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have width := Nat.size_le.mpr strict
  change (encAccount s).length ≤ storageCap n
  rw [length_encPair,length_encNat_eq_size,storageCap]
  change 2*s.1.size+1+(encCapacities s.2).length ≤ 5*n+7
  omega

theorem assess_poly : ComputableInPolyTime assess Rs S :=
  ComputableInPolyTime.iterate (count := List.length) (init := fun cs => (0,cs)) (step := tick)
    (length_list encCapacity) ((const 0).prod id') tick_poly storage_poly (fun cs i _=>storage_reachable cs i)

#print axioms choose_poly
#print axioms tick_poly
#print axioms storage_reachable
#print axioms assess_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique


