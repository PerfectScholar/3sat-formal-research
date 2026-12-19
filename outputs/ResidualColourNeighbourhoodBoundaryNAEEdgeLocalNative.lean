import ResidualColourNeighbourhoodBoundaryNAEEdgeLocalClosure

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 18500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev S := encPair C V
private abbrev P := encPair C N
private abbrev PairInput := encPair P N
private abbrev M := encOption S

private theorem touches_poly :
    ComputableInPolyTime (fun p : List Nat × Row => touches p.1 p.2) (encPair V R) B := by
  let args := fst (encPair V R) L
  let literal := snd (encPair V R) L
  exact anyWithInput (test := fun (p : List Nat × Row) (l : Lit) => p.1.contains l.1)
    (snd V R) (contains args.fst' literal.fst')

private theorem affected_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => affected p.1 p.2) S C := by
  let ctx := fst S R
  let row := snd S R
  exact filterWithInput (test := fun (p : Formula × List Nat) r => touches p.2 r)
    (fst C V) (touches_poly.comp (ctx.snd'.prod row))

private theorem untouched_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => untouched p.1 p.2) S C := by
  let ctx := fst S R
  let row := snd S R
  exact filterWithInput (test := fun (p : Formula × List Nat) r => !touches p.2 r)
    (fst C V) (bool_not.comp (touches_poly.comp (ctx.snd'.prod row)))

theorem local_decode_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => localDecode p.1 p.2) S (encOption C) := by
  let body := affected_poly
  let masked := decode_poly.comp (body.prod (snd C V))
  let keep := untouched_poly.comp (fst S C)
  let part := snd S C
  let finish := optionElimWithInput (body := fun (p : Formula × List Nat) g => some (g ++ untouched p.1 p.2))
    masked (const (encOut := encOption C) none) ((optionSome C).comp (listAppend' part keep))
  refine (((listIsEmpty' R).comp body).ite (const none) finish).of_enc_eq ?_
  intro p
  by_cases empty : (affected p.1 p.2).isEmpty = true
  · simp [localDecode,empty]
  · cases found : decode (affected p.1 p.2) p.2 <;> simp [localDecode,empty,found]

private theorem try_pair_poly :
    ComputableInPolyTime (fun p : (Formula × Nat) × Nat => tryPair p.1.1 p.1.2 p.2) PairInput M := by
  let p := fst P N
  let y := snd P N
  let x := p.snd'
  let mask := cons' x (cons' y (const (encOut := V) []))
  let ordered := binary_lt' x y
  let same := beq (hit_poly.comp p) (hit_poly.comp (p.fst'.prod y))
  let verified := local_decode_poly.comp (p.fst'.prod mask)
  let output := (snd PairInput C).prod (mask.comp (fst PairInput C))
  let edit := optionElimWithInput
    (body := fun (p : (Formula × Nat) × Nat) g => some (g,[p.1.2,p.2]))
    verified (const (encOut := M) none) ((optionSome S).comp output)
  refine ((bool_and' ordered same).ite edit (const none)).of_enc_eq ?_
  rintro ⟨⟨f,x⟩,y⟩
  by_cases viable : (decide (x < y) && hitRows f x == hitRows f y) = true
  · cases found : localDecode f [x,y] <;> simp [tryPair,viable,found]
  · simp [tryPair,viable]

private theorem try_name_poly : ComputableInPolyTime (fun p : Formula × Nat => tryName p.1 p.2) P M :=
  findSome_poly (offer := fun (p : Formula × Nat) y => tryPair p.1 p.2 y)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) try_pair_poly

theorem locate_poly : ComputableInPolyTime locate C M :=
  findSome_poly (offer := tryName) (CNF.computableInPolyTime_distinctVars N) try_name_poly

private theorem tick_poly : ComputableInPolyTime tick S S := by
  let search := locate_poly.comp (fst C V)
  let state := fst S S
  let result := snd S S
  let history := (AutarkyProfile.dedup_poly N).comp (listAppend' state.snd' result.snd')
  let update := optionElimWithInput
    (body := fun (s : State) (edit : State) => (edit.1,(s.2 ++ edit.2).dedup))
    search (id' (encIn := S)) (result.fst'.prod history)
  refine update.of_enc_eq ?_
  intro s
  cases h : locate s.1 <;> simp [tick,h]

private theorem name_bits {f : Formula} {x : Nat} (used : x ∈ f.vars) :
    (N x).length ≤ (C f).length := by
  obtain ⟨r,inF,b,inR⟩ := CNF.mem_vars.mp used
  exact (length_le_encPair_left N B (x,b)).trans
    ((length_le_encList_of_mem L inR).trans (length_le_encList_of_mem R inF))

private theorem formula_cost (f g : Formula) (known : List.Subset g.vars f.vars) :
    (C g).length ≤ g.length + (2*(4*(C f).length+5))*g.vars.length := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons r rest ih =>
    have cost (l : Lit) (used : l ∈ r) : (L l).length ≤ 2*(C f).length+2 := by
      have name := name_bits (known (CNF.mem_vars.mpr ⟨r,List.mem_cons_self,l.2,used⟩))
      simp only [length_encPair,encBool_apply,List.length_singleton]
      omega
    have size := length_encList_le L r cost
    have restBound := ih (fun _ live => known (by rw [vars_cons]; exact List.mem_append_right _ live))
    change (encList R (r::rest)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,vars_cons,List.length_append,List.length_map,List.length_cons]
    change 2*(R r).length+1+(C rest).length ≤ _
    have framed : 2*(2*(C f).length+2)+1 = 4*(C f).length+5 := by omega
    rw [framed] at size
    have left : 2*(R r).length ≤ (2*(4*(C f).length+5))*r.length := by
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 2 size
    rw [Nat.mul_add]
    omega

private def storage (f : Formula) : Nat :=
  let n := (C f).length
  2*(n + (2*(4*n+5))*n)+1+n*(2*n+1)

theorem storage_bounds {f : Formula} {s : State} (valid : RunSpec f s) :
    (S s).length ≤ storage f := by
  let n := (C f).length
  have count : s.1.length ≤ n := valid.rows.trans (length_le_length_encList R f)
  have lits : s.1.vars.length ≤ n := valid.literals.trans (SAT.length_vars_le f)
  have main := formula_cost f s.1 valid.names
  have formula : (C s.1).length ≤ n + (2*(4*n+5))*n :=
    main.trans (Nat.add_le_add count (Nat.mul_le_mul_left _ lits))
  have chosen : s.2.Subperm f.distinctVars :=
    List.subperm_of_subset valid.unique (fun _ used => CNF.mem_distinctVars.mpr (valid.marks used))
  have inventory : f.distinctVars.Subperm f.vars :=
    List.subperm_of_subset (CNF.nodup_distinctVars f) (fun _ used => CNF.mem_distinctVars.mp used)
  have names : f.distinctVars.length ≤ n := inventory.length_le.trans (SAT.length_vars_le f)
  have size : (V s.2).length ≤ n*(2*n+1) :=
    (length_encList_le N s.2 (fun _ used => name_bits (valid.marks used))).trans
      (Nat.mul_le_mul_right _ (chosen.length_le.trans names))
  change (encPair C V s).length ≤ _
  rw [length_encPair]
  change 2*(C s.1).length+1+(V s.2).length ≤ storage f
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 formula) 1) size

theorem run_poly : ComputableInPolyTime run C S := by
  let fuel := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  let start := (id' (encIn := C)).prod (const (encOut := V) [])
  let step := tick_poly.comp (snd C S)
  have n : PolyBounded (fun (f : Formula) => (C f).length) (fun f => (C f).length) := PolyBounded.self
  have outer : PolyBounded (fun (f : Formula) => (C f).length) storage := by
    have estimate := ((PolyBounded.const 2).mul
      (n.add (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (PolyBounded.const 5))).mul n))).add
        ((PolyBounded.const 1).add (n.mul (((PolyBounded.const 2).mul n).add (PolyBounded.const 1))))
    exact estimate.mono (fun f => by simp [storage,Nat.add_assoc])
  exact iterateWith (step := fun (_ : Formula) s => tick s) (id' (encIn := C))
    fuel start step outer (fun f i _ => storage_bounds (rounds_spec f i))

#print axioms local_decode_poly
#print axioms locate_poly
#print axioms storage_bounds
#print axioms run_poly

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure

