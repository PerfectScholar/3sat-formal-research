import ResidualPhaseGate
import ResidualPhaseAliasNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

/-! Check and discover Boolean bindings on native binary inputs. -/
namespace CanonicalResidual.PhaseJoin.Gate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Bucket (Query names encQuery)

abbrev encPorts := encPair encNat encNat
abbrev encBoolPair := encPair encBool encBool
abbrev encTable := encPair encBoolPair encBoolPair
abbrev encBinding := encPair encNat (encPair encPorts encTable)
abbrev encBindings := encList encBinding
abbrev encProbe := encPair encQuery encPorts
private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat

private theorem blocksLit_poly (x y z : Bool) :
    ComputableInPolyTime (fun p : Probe × Literal Nat => blocksLit p.1 x y z p.2)
      (encPair encProbe encLit) encBool := by
  let p := fst encProbe encLit
  let l := snd encProbe encLit
  have q := beq l (p.fst'.snd'.prod (const (!z)))
  have a := beq l (p.snd'.fst'.prod (const (!x)))
  have b := beq l (p.snd'.snd'.prod (const (!y)))
  exact bool_or' (bool_or' q a) b

set_option maxHeartbeats 900000 in
theorem blocked_poly (x y z : Bool) :
    ComputableInPolyTime (fun p => blocked p x y z) encProbe encBool := by
  let ctx := encPair encProbe encRow
  have row : ComputableInPolyTime (fun p : Probe × Clause Nat => p.2.all (blocksLit p.1 x y z))
      ctx encBool :=
    allWithInput (test := fun (p : Probe × Clause Nat) l => blocksLit p.1 x y z l) (snd encProbe encRow)
      ((blocksLit_poly x y z).comp ((fst ctx encLit).fst'.prod (snd ctx encLit)))
  exact anyWithInput (test := fun (p : Probe) r => r.all (blocksLit p x y z))
    (Alias.frames_poly.comp (fst encQuery encPorts).fst') row

private theorem complete_poly (x y : Bool) :
    ComputableInPolyTime (fun p => complete p x y) encProbe encBool :=
  bool_or' (blocked_poly x y false) (blocked_poly x y true)

theorem accepted_poly : ComputableInPolyTime accepted encProbe encBool := by
  let ports := snd encQuery encPorts
  have order := bool_and' (binary_lt' ports.fst' ports.snd')
    (binary_lt' ports.snd' (fst encQuery encPorts).snd')
  have low := bool_and' (complete_poly false false) (complete_poly false true)
  have high := bool_and' (complete_poly true false) (complete_poly true true)
  exact bool_and' order (bool_and' low high)

theorem binding_poly : ComputableInPolyTime binding encProbe encBinding :=
  (fst encQuery encPorts).snd'.prod ((snd encQuery encPorts).prod
    (((blocked_poly false false false).prod (blocked_poly false true false)).prod
      ((blocked_poly true false false).prod (blocked_poly true true false))))

theorem pairs_poly : ComputableInPolyTime pairs encNames (encList encPorts) := by
  let inner := encPair encNames encNat
  have row : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map (p.2,·)) inner (encList encPorts) :=
    mapWithInput (f := fun (p : List Nat × Nat) v => (p.2,v)) (fst encNames encNat)
      ((fst inner encNat).snd'.prod (snd inner encNat))
  exact flatMapWithInput (f := fun (vs : List Nat) u => vs.map (u,·)) id' row

theorem choose_poly : ComputableInPolyTime choose encQuery (encOption encPorts) :=
  findWithInput (test := fun (q : Query) p => accepted (q,p))
    (pairs_poly.comp (Bucket.names_poly.comp (fst encNetwork encNat))) accepted_poly

theorem offer_poly : ComputableInPolyTime offer encQuery encBindings :=
  optionElimWithInput (body := fun q p => [binding (q,p)]) choose_poly (const [])
    (cons' binding_poly (const []))

theorem orderedNames_poly : ComputableInPolyTime orderedNames encNetwork encNames := by
  let cap := encPair encNetwork encNat
  exact insertionSortWithInput (r := fun (_ : Network) a b => a ≤ b) Bucket.names_poly
    (binary_le' (fst cap encNat).snd' (snd cap encNat))

theorem discover_poly : ComputableInPolyTime discover encNetwork encBindings :=
  flatMapWithInput (f := fun (net : Network) v => offer (net,v)) orderedNames_poly offer_poly

private theorem encTable_size (t : Table) : (encTable t).length = 13 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem binding_size (g : Binding) (leftPort : g.2.1.1 ≤ g.1) (rightPort : g.2.1.2 ≤ g.1) :
    (encBinding g).length ≤ 8*(encNat g.1).length+17 := by
  have left := length_encNat_mono leftPort
  have right := length_encNat_mono rightPort
  have table := encTable_size g.2.2
  change (encPair encNat (encPair (encPair encNat encNat) encTable) g).length ≤ _
  simp only [length_encPair] at table ⊢
  omega

theorem singleton_size (g : Binding) (leftPort : g.2.1.1 ≤ g.1) (rightPort : g.2.1.2 ≤ g.1) :
    (encBindings [g]).length ≤ 35*(encList encNat [g.1]).length := by
  have bits := binding_size g leftPort rightPort
  simp only [encBindings,encList_cons,encList_nil,List.length_append,length_frame,List.length_nil]
  omega

private theorem offer_size (q : Query) : (encBindings (offer q)).length ≤ 35*(encNames [q.2]).length := by
  cases h : choose q with
  | none => simp [offer,h,encBindings]
  | some p =>
    have valid := accepted_valid (List.find?_some (p := fun p => accepted (q,p)) h)
    rw [offer,h,Option.elim_some]
    exact singleton_size (binding (q,p)) valid.1.le valid.2.1.le

theorem ordered_scan_size (net : Network) (emit : Nat → List Binding)
    (one : ∀ v, (encBindings (emit v)).length ≤ 35*(encList encNat [v]).length) :
    (encBindings ((orderedNames net).flatMap emit)).length ≤ 35*(encNames (names net)).length := by
  have bound (vs : List Nat) :
      (encBindings (vs.flatMap emit)).length ≤ 35*(encNames vs).length := by
    induction vs with
    | nil => simp [encBindings,encNames]
    | cons v rest ih =>
      have add := one v
      change (encBindings (emit v ++ (rest.flatMap emit))).length ≤
        35*(encNames ([v]++rest)).length
      simp only [encBindings,encNames,encList_append,List.length_append] at add ih ⊢
      omega
  have perm := (List.perm_insertionSort (· ≤ ·) (names net)).flatMap_right (frame ∘ encNat)
  have size : (encNames (orderedNames net)).length = (encNames (names net)).length := perm.length_eq
  exact (bound _).trans_eq (congrArg (35*·) size)

theorem discover_size (net : Network) : (encBindings (discover net)).length ≤ 35*(encNames (names net)).length :=
  ordered_scan_size net (fun v => offer (net,v)) (fun v => offer_size (net,v))

private theorem flatMap_size {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → List β) (xs : List α) (per : ∀ a, (encList eb (f a)).length ≤ (ea a).length) :
    (encList eb (xs.flatMap f)).length ≤ (encList ea xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have first := per x
    simp only [List.flatMap_cons,encList_append,encList_cons,List.length_append,length_frame]
    omega

private theorem cnf_names_size (f : CNF Nat) : (encNames f.vars).length ≤ (encCNF f).length := by
  have shorten := length_encList_map_le encLit encNat (l := f.flatten)
    (fun l _ => length_le_encPair_left encNat encBool l)
  have flattenBits := flatMap_size encRow encLit id f (fun _ => le_rfl)
  change (encList encNat (f.flatten.map Prod.fst)).length ≤ (encList encRow f).length
  rw [List.flatMap_id] at flattenBits
  exact Nat.le_trans shorten flattenBits

private theorem factor_names_size (f : Factor) : (encNames (Bucket.factorNames f)).length ≤ (encFactor f).length := by
  have outer := cnf_names_size f.1
  have inner := flatMap_size encCNF encNat CNF.vars f.2 cnf_names_size
  change (encList encNat (f.1.vars ++ f.2.flatMap CNF.vars)).length ≤
    (encPair encCNF (encList encCNF) f).length
  rw [encList_append,List.length_append,length_encPair]
  change (encNames f.1.vars).length + (encList encNat (f.2.flatMap CNF.vars)).length ≤ _
  omega

theorem names_size_input (net : Network) : (encList encNat (names net)).length ≤ (encNetwork net).length := by
  have dedup := length_encList_sublist encNat (List.dedup_sublist (net.flatMap Bucket.factorNames))
  have scan := flatMap_size encFactor encNat Bucket.factorNames net factor_names_size
  exact dedup.trans scan

theorem discover_size_input (net : Network) : (encBindings (discover net)).length ≤ 35*(encNetwork net).length :=
  (discover_size net).trans (Nat.mul_le_mul_left _ (names_size_input net))

end CanonicalResidual.PhaseJoin.Gate

#print axioms CanonicalResidual.PhaseJoin.Gate.discover_poly
#print axioms CanonicalResidual.PhaseJoin.Gate.discover_size
#print axioms CanonicalResidual.PhaseJoin.Gate.discover_size_input
