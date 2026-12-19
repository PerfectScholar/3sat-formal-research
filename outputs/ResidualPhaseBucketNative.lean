import ResidualPhaseBucket

/-! The shared-variable step is native polynomial time and adds bounded-size table data. -/
namespace CanonicalResidual.PhaseJoin.Bucket

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample assignment)

abbrev encQuery := encPair encNetwork encNat
private abbrev encNames := encList encNat
private abbrev encSample := encList encNat
private abbrev encTable := encList encSample
private abbrev encPhases := encList encCNF
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private theorem factorNames_poly : ComputableInPolyTime factorNames encFactor encNames := by
  let vars := CNF.computableInPolyTime_vars encNat
  have phaseVars : ComputableInPolyTime (fun (f : Factor × CNF Nat) => f.2.vars)
      (encPair encFactor encCNF) encNames := vars.comp (snd encFactor encCNF)
  have branches := flatMapWithInput (f := fun (_ : Factor) (f : CNF Nat) => f.vars)
    (snd encCNF encPhases) phaseVars
  exact listAppend' (vars.comp (fst encCNF encPhases)) branches

theorem names_poly : ComputableInPolyTime names encNetwork encNames := by
  have collected := flatMapWithInput (f := fun (_ : Network) (f : Factor) => factorNames f)
    (id' (encIn := encNetwork)) (factorNames_poly.comp (snd encNetwork encFactor))
  exact (AutarkyProfile.dedup_poly encNat).comp collected

private theorem touches_poly :
    ComputableInPolyTime (fun p : Query × Factor => touches p.1.2 p.2)
      (encPair encQuery encFactor) encBool :=
  contains (factorNames_poly.comp (snd encQuery encFactor)) (fst encQuery encFactor).snd'

theorem incident_poly : ComputableInPolyTime incident encQuery encNetwork :=
  filterWithInput (test := fun (q : Query) f => touches q.2 f)
    (fst encNetwork encNat) touches_poly

theorem untouched_poly : ComputableInPolyTime untouched encQuery encNetwork :=
  filterWithInput (test := fun (q : Query) f => !touches q.2 f)
    (fst encNetwork encNat) (bool_not.comp touches_poly)

theorem boundary_poly : ComputableInPolyTime boundary encQuery encNames :=
  filterWithInput (test := fun (q : Query) v => v != q.2) (names_poly.comp incident_poly)
    (bool_not.comp (beq (snd encQuery encNat) (fst encQuery encNat).snd'))

private def setSample (bit : Bool) (s : Sample) (v : Nat) : Sample :=
  if bit then v :: s else s.filter (· != v)

private theorem read_setSample (bit : Bool) (s : Sample) (v : Nat) :
    assignment (setSample bit s v) = Function.update (assignment s) v bit := by
  funext x
  by_cases h : x = v
  · subst x
    cases bit <;> simp [setSample,assignment,List.mem_filter]
  · cases bit <;> simp [setSample,assignment,List.mem_filter,h]

private theorem setSample_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Sample × Nat => setSample bit p.1 p.2)
      (encPair encSample encNat) encSample := by
  cases bit
  · let ctx := encPair encSample encNat
    exact filterWithInput (test := fun (p : Sample × Nat) x => x != p.2)
      (fst encSample encNat) (bool_not.comp (beq (snd ctx encNat) (fst ctx encNat).snd'))
  · exact cons' (snd encSample encNat) (fst encSample encNat)

private abbrev encSampled := encPair encQuery encSample

private theorem test_poly :
    ComputableInPolyTime (fun p : Query × Sample => projectBucket p.1 (assignment p.2)) encSampled encBool := by
  let q := fst encQuery encSample
  let s := snd encQuery encSample
  let hit := incident_poly.comp q
  have read (bit : Bool) := (setSample_poly bit).comp (s.prod q.snd')
  have branch (bit : Bool) := eval_poly.comp' (hit.prod (read bit))
  exact (bool_or' (branch false) (branch true)).of_enc_eq (fun p => by
    simp only [projectBucket,Function.comp_apply,read_setSample])

private theorem rejected_poly (k : Nat) : ComputableInPolyTime (rejected k) encQuery encTable :=
  filterWithInput (test := fun (p : Query) s => !projectBucket p (assignment s))
    ((TernaryTable.samples_poly k).comp boundary_poly) (bool_not.comp test_poly)

private theorem deny_poly :
    ComputableInPolyTime (fun p : List Nat × Sample => deny p.1 p.2) (encPair encNames encSample) encRow := by
  let args := encPair encNames encSample
  let v := snd args encNat
  let s := (fst args encNat).snd'
  exact mapWithInput (f := fun (p : List Nat × Sample) v => (v,!(assignment p.2 v)))
    (fst encNames encSample) (v.prod (bool_not.comp (contains s v)))

theorem table_poly (k : Nat) : ComputableInPolyTime (table k) encQuery encCNF := by
  let query := fst encQuery encSample
  let sample := snd encQuery encSample
  exact mapWithInput (f := fun (q : Query) s => deny (boundary q) s) (rejected_poly k)
    (deny_poly.comp ((boundary_poly.comp query).prod sample))

set_option maxHeartbeats 800000 in
theorem step_poly (k : Nat) : ComputableInPolyTime (step k) encQuery (encOption encNetwork) := by
  have fits := unary_le' ((length_list encNat).comp boundary_poly) (const k)
  have node : ComputableInPolyTime (summary k) encQuery encFactor :=
    (table_poly k).prod (const ([[]] : List (CNF Nat)))
  have singleton := cons' node (const ([] : Network))
  have result := listAppend' untouched_poly singleton
  exact (fits.ite ((optionSome encNetwork).comp result) (const none)).of_enc_eq
    (fun q => by simp only [step,Function.comp_apply,decide_eq_true_eq])

def alphabetSize (net : Network) : Nat := (encNames (names net)).length

private def rowBudget (k a : Nat) : Nat := k*(4*a+5)
private def tableBudget (k a : Nat) : Nat := 2^k*(2*rowBudget k a+1)

def growth (k a : Nat) : Nat := 4*tableBudget k a + 5

theorem growth_affine (k a : Nat) :
    growth k a = (32 * 2^k * k)*a + (4*2^k*(10*k+1)+5) := by
  unfold growth tableBudget rowBudget
  ring

theorem alphabetSize_polyBounded :
    PolyBounded (fun net => (encNetwork net).length) alphabetSize :=
  names_poly.polyBounded_length

private theorem encoded_table {k : Nat} {q : Query} {seed : Network} (fits : (boundary q).length ≤ k)
    (within : names q.1 ⊆ names seed) :
    (encCNF (table k q)).length ≤ tableBudget k (alphabetSize seed) := by
  let a := alphabetSize seed
  have rowBound (r : Clause Nat) (hr : r ∈ table k q) : (encRow r).length ≤ rowBudget k a := by
    have lit (l : Literal Nat) (hl : l ∈ r) : (encLit l).length ≤ 2*a+2 := by
      have vis : l.1 ∈ names seed := within (boundary_live (table_vars (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)))
      have bits : (encNat l.1).length ≤ a :=
        SizedListEncoding.length_elem_le (encA := encNat) (encL := encNames) _ _ vis
      change (encPair encNat encBool l).length ≤ _
      rw [length_encPair]
      have sign : (encBool l.2).length = 1 := by cases l.2 <;> rfl
      omega
    have bound := (length_encList_le encLit r lit).trans (Nat.mul_le_mul_right _ (table_width fits hr))
    change (encList encLit r).length ≤ rowBudget k a
    convert bound using 1
    unfold rowBudget
    ring
  change (encList encRow (table k q)).length ≤ tableBudget k a
  exact (length_encList_le encRow _ rowBound).trans (Nat.mul_le_mul_right _ (table_rows k q))

theorem step_growth {k : Nat} {q : Query} {out seed : Network} (found : step k q = some out)
    (within : names q.1 ⊆ names seed) :
    (encNetwork out).length ≤ (encNetwork q.1).length + growth k (alphabetSize seed) := by
  obtain ⟨fits,rfl⟩ := step_spec found
  have keep : (encList encFactor (untouched q)).length ≤ (encNetwork q.1).length :=
    length_encList_sublist encFactor List.filter_sublist
  have fresh := encoded_table fits within
  change (encList encFactor (untouched q ++ [summary k q])).length ≤ _
  simp only [encList_append,encList_cons,List.length_append,length_frame,encList_nil,List.length_nil,
    summary,growth]
  change (encList encFactor (untouched q)).length +
    (2 * (encPair encCNF (encList encCNF) (table k q,[[]])).length + 1) + 0 ≤ _
  rw [length_encPair]
  change (encList encFactor (untouched q)).length +
    (2 * (2 * (encCNF (table k q)).length + 2 * (encList encCNF [[]]).length) + 1) + 0 ≤ _
  have terminal : (encList encCNF ([[]] : List (CNF Nat))).length = 1 := by decide
  rw [terminal]
  omega

end CanonicalResidual.PhaseJoin.Bucket

#print axioms CanonicalResidual.PhaseJoin.Bucket.step_poly
#print axioms CanonicalResidual.PhaseJoin.Bucket.step_growth
