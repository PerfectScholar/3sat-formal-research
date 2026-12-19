import ResidualProbeSharedSeedPairCoverEliminateEntry

/-! Include recognition, local table emission, table size, and the whole elimination loop. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Row := encPair Ns N
private abbrev Rs := encList Row
private abbrev T := encPair Ns Rs
private abbrev F := encList T
private abbrev K := encPair N F
private abbrev X := encPair F N
private abbrev W := encPair (encPair Es Es) N

set_option maxHeartbeats 1500000

theorem names_poly : ComputableInPolyTime names F Ns :=
  (AutarkyProfile.dedup_poly N).comp
    (flatMapWithInput (f := fun (_ : Network) t => t.1) id' (snd F T).fst')

theorem project_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => project p.1 p.2) (encPair Ns Ns) Ns :=
  filterWithInput (test := fun (p : List Nat × List Nat) x => p.2.contains x)
    (fst Ns Ns) (contains (fst (encPair Ns Ns) N).snd' (snd (encPair Ns Ns) N))

private theorem lookup_poly :
    ComputableInPolyTime (fun p : CoverPlateau.CostRows × List Nat => lookup p.1 p.2) (encPair Rs Ns) N := by
  let ctx := encPair Rs Ns
  have first := findWithInput (test := fun (p : CoverPlateau.CostRows × List Nat) row => row.1 == p.2)
    (fst Rs Ns) (beq (snd ctx Row).fst' (fst ctx Row).snd')
  have cost := optionMapWithInput (f := fun (_ : CoverPlateau.CostRows × List Nat) row => row.2)
    first (snd ctx Row).snd'
  exact optionGetDWithInput cost (const 0)

theorem read_poly : ComputableInPolyTime (fun p : List Nat × Table => read p.1 p.2) (encPair Ns T) N := by
  let table := snd Ns T
  let key := project_poly.comp (table.fst'.prod (fst Ns T))
  exact lookup_poly.comp (table.snd'.prod key)

theorem energy_poly : ComputableInPolyTime (fun p : Network × List Nat => energy p.1 p.2)
    (encPair F Ns) N := by
  let ctx := encPair F Ns
  have costs := mapWithInput (f := fun (p : Network × List Nat) t => read p.2 t)
    (fst F Ns) (read_poly.comp ((fst ctx T).snd'.prod (snd ctx T)))
  exact binary_sum.comp costs

theorem tableOf_poly {A : Type} {enc : A ↪ List Bool} {scope : A → List Nat}
    {cost : A × List Nat → Nat} (width : Nat) (scopeTime : ComputableInPolyTime scope enc Ns)
    (priced : ComputableInPolyTime cost (encPair enc Ns) N) :
    ComputableInPolyTime (fun a => tableOf width (scope a) (fun s => cost (a,s))) enc T :=
  scopeTime.prod (mapWithInput (f := fun a s => (s,cost (a,s)))
    ((Pendant.alternatives_poly width).comp scopeTime) ((snd enc Ns).prod priced))

private theorem touches_poly :
    ComputableInPolyTime (fun p : (Network × Nat) × Table => p.2.1.contains p.1.2)
      (encPair X T) B :=
  contains (snd X T).fst' (fst X T).snd'

private theorem bucket_poly : ComputableInPolyTime (fun p : Network × Nat => bucket p.1 p.2) X F :=
  filterWithInput (test := fun (p : Network × Nat) (t : Table) => t.1.contains p.2) (fst F N) touches_poly

private theorem outside_poly : ComputableInPolyTime (fun p : Network × Nat => outside p.1 p.2) X F :=
  filterWithInput (test := fun (p : Network × Nat) (t : Table) => !t.1.contains p.2)
    (fst F N) (bool_not.comp touches_poly)

theorem outsideTime : ComputableInPolyTime (fun p : Network × Nat => outside p.1 p.2) X F := outside_poly

theorem boundary_poly : ComputableInPolyTime (fun p : Network × Nat => boundary p.1 p.2) X Ns :=
  filterWithInput (test := fun (p : Network × Nat) x => x != p.2)
    (names_poly.comp bucket_poly) (bool_not.comp (beq (snd X N) (fst X N).snd'))

private abbrev Y := encPair K N

private theorem branchCost_poly :
    ComputableInPolyTime (fun p : ((Nat × Network) × Nat) × List Nat =>
      branchCost p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair Y Ns) N := by
  let q := fst Y Ns
  let key := snd Y Ns
  have clipped := binary_add' q.fst'.fst' (const 1)
  have group := bucket_poly.comp (q.fst'.snd'.prod q.snd')
  have left := energy_poly.comp (group.prod key)
  have right := energy_poly.comp (group.prod (cons' q.snd' key))
  exact binary_min' clipped (binary_min' left right)

attribute [local irreducible] branchCost boundary

theorem emit_poly (width : Nat) :
    ComputableInPolyTime (fun p : (Nat × Network) × Nat => emit p.1.1 width p.1.2 p.2) Y T := by
  let p := fst K N
  exact tableOf_poly width (boundary_poly.comp (p.snd'.prod (snd K N))) branchCost_poly

theorem select_poly (width : Nat) : ComputableInPolyTime (select width) F (encOption N) := by
  have size := (length_list N).comp boundary_poly
  exact findWithInput (test := fun (ts : Network) v => decide ((boundary ts v).length ≤ width))
    names_poly (unary_le' size (const width))

theorem advance_poly (width : Nat) :
    ComputableInPolyTime (fun p : Nat × Network => advance p.1 width p.2) K F := by
  let p := fst K N
  have choice := (select_poly width).comp (snd N F)
  have rest := outside_poly.comp (p.snd'.prod (snd K N))
  exact optionElimWithInput (body := fun (p : Nat × Network) v => emit p.1 width p.2 v :: outside p.2 v)
    choice (snd N F) (cons' (emit_poly width) rest)

private def addedBits (width nameBits priceBits : Nat) : Nat :=
  let header := 2*(width*(2*nameBits+1))+1
  2*(header + 2^width*(2*(header+priceBits)+1))+1

private theorem emit_bits {limit width : Nat} {ts : Network} {v : Nat} {bits : Nat}
    (fits : (boundary ts v).length ≤ width) (labels : ∀ x ∈ names ts, (N x).length ≤ bits) :
    2*(T (emit limit width ts v)).length+1 ≤ addedBits width bits (N (limit+1)).length := by
  let scope := boundary ts v
  let part := width*(2*bits+1)
  have name (x : Nat) (hx : x ∈ scope) : (N x).length ≤ bits := by
    obtain ⟨t,member,active⟩ := mem_names.mp (mem_boundary.mp hx).1
    exact labels x (mem_names.mpr ⟨t,(mem_bucket.mp member).1,active⟩)
  have head : (Ns scope).length ≤ part :=
    (length_encList_le N scope name).trans (Nat.mul_le_mul_right _ fits)
  have bound (r : List Nat × Nat) (hr : r ∈ (emit limit width ts v).2) :
      (Row r).length ≤ 2*part+1+(N (limit+1)).length := by
    obtain ⟨sub,pay⟩ := emit_entry fits hr
    have key : (Ns r.1).length ≤ part :=
      (length_encList_le N r.1 (fun x hx => name x (sub.subset hx))).trans
        (Nat.mul_le_mul_right _ (sub.length_le.trans fits))
    have cost : (N r.2).length ≤ (N (limit+1)).length := length_encNat_mono pay
    rw [length_encPair]
    omega
  have rows : (Rs (emit limit width ts v).2).length ≤
      2^width*(2*(2*part+1+(N (limit+1)).length)+1) :=
    (length_encList_le Row _ bound).trans (Nat.mul_le_mul_right _ (emit_rows fits))
  change 2*(encPair Ns Rs (scope,(emit limit width ts v).2)).length+1 ≤ _
  rw [length_encPair]
  unfold addedBits
  change 2*(2*(Ns scope).length+1+(Rs (emit limit width ts v).2).length)+1 ≤
    2*((2*part+1)+2^width*(2*(2*part+1+(N (limit+1)).length)+1))+1
  omega

private theorem advance_growth (limit width : Nat) (ts : Network) (bits : Nat)
    (labels : ∀ x ∈ names ts, (N x).length ≤ bits) :
    (F (advance limit width ts)).length ≤ (F ts).length + addedBits width bits (N (limit+1)).length := by
  cases found : select width ts with
  | none => simp [advance,found]
  | some v =>
    have rest : (F (outside ts v)).length ≤ (F ts).length := length_encList_sublist T List.filter_sublist
    have row := emit_bits (limit := limit) (select_some found).2 labels
    have shape : (F (emit limit width ts v :: outside ts v)).length =
        2*(T (emit limit width ts v)).length+1+(F (outside ts v)).length := by
      simp only [length_encList,List.map_cons,List.sum_cons]
    simp only [advance,found,Option.elim_some,shape]
    omega

def emissionBits (width nameBits priceBits : Nat) : Nat := addedBits width nameBits priceBits

theorem emission_growth {limit width : Nat} {ts : Network} {v : Nat} {bits : Nat}
    (fits : (boundary ts v).length ≤ width) (labels : ∀ x ∈ names ts, (N x).length ≤ bits) :
    (F (emit limit width ts v :: outside ts v)).length ≤
      (F ts).length + emissionBits width bits (N (limit+1)).length := by
  have rest : (F (outside ts v)).length ≤ (F ts).length := length_encList_sublist T List.filter_sublist
  have row := emit_bits (limit := limit) fits labels
  have shape : (F (emit limit width ts v :: outside ts v)).length =
      2*(T (emit limit width ts v)).length+1+(F (outside ts v)).length := by
    simp only [length_encList,List.map_cons,List.sum_cons]
  rw [shape,emissionBits]
  omega

theorem emission_polyBounded {A : Type} {size nameBits priceBits : A → Nat} (width : Nat)
    (labels : PolyBounded size nameBits) (prices : PolyBounded size priceBits) :
    PolyBounded size (fun a => emissionBits width (nameBits a) (priceBits a)) := by
  have header := ((PolyBounded.const 2).mul ((PolyBounded.const width).mul
    (((PolyBounded.const 2).mul labels).add (.const 1)))).add (.const 1)
  have rows := (PolyBounded.const (2^width)).mul
    (((PolyBounded.const 2).mul (header.add prices)).add (.const 1))
  exact (((PolyBounded.const 2).mul (header.add rows)).add (.const 1))

private def turn (width : Nat) (p : Nat × Network) : Nat × Network :=
  (p.1,advance p.1 width p.2)

private theorem turn_iterate (width i : Nat) (p : Nat × Network) :
    (turn width)^[i] p = (p.1,(advance p.1 width)^[i] p.2) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem settle_poly (width : Nat) :
    ComputableInPolyTime (fun p : Nat × Network => settle p.1 width p.2) K F := by
  let net := snd N F
  let size := names_poly.comp net
  let count := (length_list N).comp size
  let limit := fst N F
  let tick : ComputableInPolyTime (turn width) K K := limit.prod (advance_poly width)
  let inc (p : Nat × Network) := addedBits width (Ns (names p.2)).length (N (p.1+1)).length
  let inv (p : Nat × Network) (i : Nat) (s : Nat × Network) :=
    s.1 = p.1 ∧ names s.2 ⊆ names p.2 ∧ (F s.2).length ≤ (F p.2).length+i*inc p
  have labelBits := size.polyBounded_length
  have priceBits := (binary_add' limit (const 1)).polyBounded_length
  have header := ((PolyBounded.const 2).mul ((PolyBounded.const width).mul
    (((PolyBounded.const 2).mul labelBits).add (.const 1)))).add (.const 1)
  have rows := (PolyBounded.const (2^width)).mul
    (((PolyBounded.const 2).mul (header.add priceBits)).add (.const 1))
  have rate : PolyBounded (fun p => (K p).length) inc :=
    (((PolyBounded.const 2).mul (header.add rows)).add (.const 1))
  have bound := PolyBounded.self.add (count.polyBounded.mul rate)
  have live := (iterate_spec count id' tick inv ?_ ?_ bound ?_).1
  · exact ((snd N F).comp live).of_enc_eq (fun p => by rw [Function.comp_apply,turn_iterate]; rfl)
  · intro p
    exact ⟨rfl,fun _ h => h,by simp⟩
  · intro p i s _ ih
    obtain ⟨eq,keep,prior⟩ := ih
    have labels (x : Nat) (hx : x ∈ names s.2) : (N x).length ≤ (Ns (names p.2)).length :=
      length_le_encList_of_mem N (keep hx)
    have grows := advance_growth s.1 width s.2 _ labels
    rw [eq] at grows
    refine ⟨eq,fun _ h => keep ((advance_names s.1 width s.2).1 h),?_⟩
    change (F (advance s.1 width s.2)).length ≤ (F p.2).length+(i+1)*inc p
    rw [eq,Nat.succ_mul]
    exact (grows.trans (Nat.add_le_add_right prior _)).trans_eq (Nat.add_assoc ..)
  · intro p i s hi hs
    obtain ⟨eq,_,body⟩ := hs
    rw [length_encPair,eq]
    have eqLen : (K p).length = 2*(N p.1).length+1+(F p.2).length := length_encPair ..
    rw [eqLen]
    exact (Nat.add_le_add_left body _).trans (by
      simp only [Nat.add_assoc]
      gcongr)

attribute [local irreducible] settle

theorem decideWithin_poly (width : Nat) :
    ComputableInPolyTime (fun p : Nat × Network => decideWithin width p.1 p.2) K (encOption B) := by
  let result := settle_poly width
  have count := (length_list N).comp (names_poly.comp result)
  have empty : ComputableInPolyTime (fun p : Nat × Network => (names (settle p.1 width p.2)).isEmpty) K B := by
    refine (unary_le' count (const 0)).of_enc_eq (fun p => ?_)
    have shape (xs : List Nat) : xs.isEmpty = decide (xs.length ≤ 0) := by cases xs <;> rfl
    exact congrArg encBool (shape _)
  have pay := energy_poly.comp (result.prod (const (encOut := Ns) []))
  exact empty.ite ((optionSome B).comp (binary_le' pay (fst N F))) (const none)

private theorem vertexTable_poly : ComputableInPolyTime (fun p : Edges × Nat => vertexTable p.1 p.2)
    (encPair Es N) T := by
  let v := fst (encPair Es N) Ns
  let x := v.snd'
  have names := cons' (snd Es N) (const ([] : List Nat))
  have weight := WeightedTwins.readWeight_poly.comp (v.fst'.prod x)
  exact tableOf_poly 1 names ((contains (snd (encPair Es N) Ns) x).ite weight (const 0))

private theorem edgeTable_poly : ComputableInPolyTime (fun p : Nat × (Nat × Nat) => edgeTable p.1 p.2)
    (encPair N E) T := by
  let e := snd N E
  let q := fst (encPair N E) Ns
  let names := (AutarkyProfile.dedup_poly N).comp (cons' e.fst' (cons' e.snd' (const ([] : List Nat))))
  let key := snd (encPair N E) Ns
  have hit := bool_or' (contains key q.snd'.fst') (contains key q.snd'.snd')
  exact tableOf_poly 2 names (hit.ite (const 0) (binary_add' q.fst' (const 1)))

theorem compile_poly : ComputableInPolyTime compile W F := by
  let graph := (fst (encPair Es Es) N).fst'
  let one := (vertexTable_poly.comp (((fst W N).fst'.snd').prod (snd W N)))
  let two := (edgeTable_poly.comp (((fst W E).snd').prod (snd W E)))
  have singles := mapWithInput (f := fun (q : WeightedQuery) x => vertexTable q.1.2 x)
    (vertices_poly.comp graph) one
  have edges := mapWithInput (f := fun (q : WeightedQuery) e => edgeTable q.2 e) graph two
  exact listAppend' singles edges

theorem run_poly (width : Nat) : ComputableInPolyTime (run width) W (encOption B) :=
  (decideWithin_poly width).comp ((snd (encPair Es Es) N).prod compile_poly)

private abbrev Cache := encPair Ns (encPair Rs N)
private abbrev C := encPair (encPair Es Ns) Cache

theorem componentScope_poly : ComputableInPolyTime
    (fun p : (Edges × List Nat) × CoverAdditive.Factor => componentScope p.1.1 p.1.2 p.2) C Ns := by
  let q := fst (encPair Es Ns) Cache
  let f := snd (encPair Es Ns) Cache
  have ports := CoverPlateau.ports_poly.comp (q.fst'.prod f.fst')
  exact filterWithInput (test := fun (p : (Edges × List Nat) × CoverAdditive.Factor) x => p.1.2.contains x)
    ports (contains (fst C N).fst'.snd' (snd C N))

theorem componentTable_poly (width : Nat) : ComputableInPolyTime
    (fun p : (Edges × List Nat) × CoverAdditive.Factor => componentTable width p.1.1 p.1.2 p.2) C T := by
  let q := fst C Ns
  let s := snd C Ns
  have price := CoverAdditive.factorCost_poly.comp ((q.fst'.fst'.prod s).prod q.snd')
  exact tableOf_poly width componentScope_poly price

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate
