import ResidualNAEChainSaturate
import ResidualNAEChainRewriteNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Nat.Size

/-! Bound actual encoded states throughout fresh-name allocation and iteration. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encSweep := encPair encBool encCNF

theorem fuel_poly : ComputableInPolyTime fuel encCNF encUnary := by
  have occurrences := (length_list encNat).comp (CNF.computableInPolyTime_vars encNat)
  exact unary_add' occurrences (length_list BatchBinary.encRow)

theorem fuel_le_input (f : CNF Nat) : fuel f ≤ (encCNF f).length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    have row : r.length ≤ (BatchBinary.encRow r).length := length_le_length_encList BatchBinary.encLit r
    have split : fuel (r::f) = r.length+fuel f+1 := by
      simp only [fuel,CNF.vars,List.flatten_cons,List.map_append,List.length_append,List.length_map,List.length_cons]
      omega
    have size : (encCNF (r::f)).length = 2*(BatchBinary.encRow r).length+1+(encCNF f).length := by
      change (encList BatchBinary.encRow (r::f)).length = _
      rw [length_encList,List.map_cons,List.sum_cons,← length_encList]
      rfl
    omega

private theorem binary_length {v b : Nat} (within : v < 2^b) : (encNat v).length ≤ b := by
  rw [encNat_apply,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr within

theorem advance_poly : ComputableInPolyTime advance encSweep encSweep := by
  let formula := snd encBool encCNF
  let input := encPair encSweep encCandidate
  have packed := ((fst encSweep encCandidate).snd').prod (snd encSweep encCandidate)
  have found : ComputableInPolyTime (fun p : SweepState × Candidate => (false,output (p.1.2,p.2)))
      input encSweep := (const false).prod (output_poly.comp packed)
  have scan := optionElimWithInput (body := fun (s : SweepState) c => (false,output (s.2,c)))
    (locate_poly.comp formula) ((const true).prod formula) found
  exact (fst encBool encCNF).ite id' scan

private def widthLimit (f : CNF Nat) : Nat := fuel f+3

def bitLimit (f : CNF Nat) (n : Nat) : Nat :=
  (encCNF f).length + n*nameFactor (fuel f) (widthLimit f)

private def invariant (f : CNF Nat) (n : Nat) (s : SweepState) : Prop :=
  potential s.2 ≤ fuel f ∧ (∀ r ∈ s.2, r.length ≤ widthLimit f) ∧
    namesBelow s.2 (2^bitLimit f n)

private theorem initial_bound (f : CNF Nat) : invariant f 0 (false,f) := by
  refine ⟨potential_le_fuel f,?_,?_⟩
  · intro r hr
    have h : r.length ≤ f.vars.length := by
      rw [CNF.length_vars]
      exact List.le_sum_of_mem (List.mem_map_of_mem hr)
    unfold widthLimit fuel
    omega
  · intro v used
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
    have a := length_le_encPair_left encNat encBool (v,b)
    have c := length_le_encList_of_mem BatchBinary.encLit lit
    have d := length_le_encList_of_mem BatchBinary.encRow hr
    have bound : (encNat v).length ≤ (encCNF f).length := a.trans (c.trans d)
    rw [encNat_apply,Nat.size_eq_bits_len] at bound
    simpa only [bitLimit,Nat.zero_mul,Nat.add_zero] using Nat.size_le.mp bound

private theorem step_bound (f : CNF Nat) (n : Nat) {s t : SweepState}
    (holds : invariant f n s) (potential_le : potential t.2 ≤ potential s.2)
    (row_cases : ∀ r ∈ t.2, r ∈ s.2 ∨ r.length ≤ 3)
    (name_growth : ∀ {m w N : Nat}, 0 < N → s.2.length ≤ m →
      (∀ r ∈ s.2, r.length ≤ w) → namesBelow s.2 N → namesBelow t.2 (nameFactor m w*N)) :
    invariant f (n+1) t := by
  obtain ⟨count,width,names⟩ := holds
  refine ⟨potential_le.trans count,?_,?_⟩
  · intro r hr
    exact (row_cases r hr).elim (width r) (fun small => small.trans (by unfold widthLimit; omega))
  · intro v hv
    let k := nameFactor (fuel f) (widthLimit f)
    have rows : s.2.length ≤ fuel f := (Nat.le_add_left ..).trans count
    have smaller := name_growth (Nat.pow_pos (by decide)) rows width names v hv
    calc
      v < k * 2^bitLimit f n := smaller
      _ ≤ 2^k * 2^bitLimit f n := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^bitLimit f (n+1) := by rw [← pow_add]; congr 1; unfold bitLimit; dsimp [k]; ring

def stateSize (f : CNF Nat) : Nat :=
  fuel f*(2*(widthLimit f*(4*bitLimit f (fuel f+1)+5))+1)+3

private theorem stateSize_poly : PolyBounded (fun f => (encCNF f).length) stateSize := by
  have b := fuel_poly.polyBounded
  have w : PolyBounded (fun f => (encCNF f).length) widthLimit := b.add (.const 3)
  have k : PolyBounded (fun f => (encCNF f).length) (fun f => nameFactor (fuel f) (widthLimit f)) :=
    ((w.mul b).add ((PolyBounded.const 8).mul b)).add (.const 8)
  have e : PolyBounded (fun f => (encCNF f).length) (fun f => bitLimit f (fuel f+1)) :=
    PolyBounded.self.add ((b.add (.const 1)).mul k)
  exact (b.mul (((PolyBounded.const 2).mul (w.mul (((PolyBounded.const 4).mul e).add (.const 5)))).add (.const 1))).add (.const 3)

private theorem encoded_state_bound (f : CNF Nat) (n : Nat) (s : SweepState) (enough : n ≤ fuel f+1)
    (holds : invariant f n s) : (encSweep s).length ≤ stateSize f := by
  obtain ⟨count,rows,names⟩ := holds
  let e := bitLimit f (fuel f+1)
  let w := widthLimit f
  have atMost : bitLimit f n ≤ e := by
    unfold e bitLimit
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ enough) _
  have litBits (r : Clause Nat) (listed : r ∈ s.2) (l : Literal Nat) (used : l ∈ r) :
      (BatchBinary.encLit l).length ≤ 2*e+2 := by
    rcases l with ⟨v,b⟩
    have name := names v (CNF.mem_vars.mpr ⟨r,listed,b,used⟩)
    have bits := (binary_length name).trans atMost
    change (encPair encNat encBool (v,b)).length ≤ _
    rw [length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  have rowBits (r : Clause Nat) (listed : r ∈ s.2) : (BatchBinary.encRow r).length ≤ w*(4*e+5) := by
    have bound := length_encList_le BatchBinary.encLit r (litBits r listed)
    rw [show 2*(2*e+2)+1 = 4*e+5 by omega] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (rows r listed))
  have fBits := length_encList_le BatchBinary.encRow s.2 rowBits
  have nRows : s.2.length ≤ fuel f := (Nat.le_add_left ..).trans count
  have cap := fBits.trans (Nat.mul_le_mul_right _ nRows)
  change (encPair encBool encCNF s).length ≤ stateSize f
  rw [length_encPair]
  simp only [encBool_apply,List.length_singleton]
  rw [Nat.add_comm (2*1+1)]
  exact Nat.add_le_add_right cap 3

theorem bounded_sweep_poly (move : SweepState → SweepState)
    (native : ComputableInPolyTime move encSweep encSweep)
    (potential_le : ∀ s, potential (move s).2 ≤ potential s.2)
    (row_cases : ∀ s r, r ∈ (move s).2 → r ∈ s.2 ∨ r.length ≤ 3)
    (name_growth : ∀ s {m w N : Nat}, 0 < N → s.2.length ≤ m →
      (∀ r ∈ s.2, r.length ≤ w) → namesBelow s.2 N → namesBelow (move s).2 (nameFactor m w*N)) :
    ComputableInPolyTime (fun f : CNF Nat => move^[fuel f+1] (false,f)) encCNF encSweep := by
  have count := unary_add' fuel_poly (const 1)
  have init : ComputableInPolyTime (fun f : CNF Nat => (false,f)) encCNF encSweep := (const false).prod id'
  exact (iterate_spec count init native invariant initial_bound
    (fun f n s _ h => step_bound f n h (potential_le s) (row_cases s) (name_growth s))
    stateSize_poly encoded_state_bound).1

theorem prepareState_poly : ComputableInPolyTime prepareState encCNF encSweep := by
  have formula (s : SweepState) : (advance s).2 = if s.1 then s.2 else rewrite s.2 := by
    rcases s with ⟨flag,f⟩
    cases flag
    · simpa using advance_formula (initial_sound f)
    · simp [advance]
  apply bounded_sweep_poly advance advance_poly
  · intro s
    rw [formula]
    split
    · exact le_rfl
    · exact rewrite_potential _
  · intro s r listed
    rw [formula] at listed
    split at listed
    · exact Or.inl listed
    · exact rewrite_row_cases listed
  · intro s m w N positive rows width names
    rw [formula]
    split
    · have one : 1 ≤ nameFactor m w := by unfold nameFactor; omega
      have grows : N ≤ nameFactor m w * N := by simpa using Nat.mul_le_mul_right N one
      exact fun u hu => (names u hu).trans_le grows
    · exact rewrite_names_below _ positive rows width names

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  (snd encBool encCNF).comp prepareState_poly

theorem prepare_threeSAT {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : prepare f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ prepare f, r.length ≤ 3) ∧ (prepare f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  exact ⟨fun h => ⟨width,(prepare_sat f).mp h.2⟩,fun h => ⟨prepare_width width,(prepare_sat f).mpr h.2⟩⟩

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.prepare_poly
#print axioms CanonicalResidual.NAEChain.Rewrite.fuel_le_input
