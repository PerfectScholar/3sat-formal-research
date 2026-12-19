import ResidualAffineSignalExteriorSupportCliqueCorePolarNative
import SupportBlindNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Encoding (real keys denial board chooseEither demandOf widen demands prepare)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)
open PhaseJoin.AffinePropagationBarrier (admissible_iff)
open DistinctSupports (DistinctThree)

set_option maxRecDepth 8100
set_option maxHeartbeats 6200000

theorem key_denial (i : Nat) : keyOf (denial i) = i := by
  simp [keyOf,denial,Lower.rail_coordinate]

theorem boards_recognized (ns : Names) : (board ns).all paired = true := by
  apply List.all_eq_true.mpr
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  simp [paired,key_denial]

theorem board_keys (cap : Nat) (f : CNF Nat) : pairedKeys (prepare cap f) = keys cap f := by
  simp [pairedKeys,prepare,board,List.map_map,Function.comp_def,key_denial]

theorem band_discharged (ns : Names) (i : Nat) : discharged (ns,signedRow (chooseEither i)) = true := by
  have low : (i,false) ∈ signedRow (chooseEither i) := signedRow_mem.mpr
    ⟨Lower.rail i false,Encoding.rail_in_band i false,signed_rail i false⟩
  have high : (i,true) ∈ signedRow (chooseEither i) := signedRow_mem.mpr
    ⟨Lower.rail i true,Encoding.rail_in_band i true,signed_rail i true⟩
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨(i,false),low,List.contains_iff_mem.mpr high⟩))

theorem quotient_body (cap : Nat) (f : CNF Nat) :
    quotient (keys cap f,demands cap f) =
      (f.map fun r => signedRow (widen (r.map demandOf))).filter (fun r => !discharged (keys cap f,r)) := by
  have drop : (((keys cap f).map chooseEither).map signedRow).filter (fun r => !discharged (keys cap f,r)) = [] := by
    have marked (r : Clause Nat) (used : r ∈ ((keys cap f).map chooseEither).map signedRow) :
        (!discharged (keys cap f,r)) = false := by
      obtain ⟨band,inBands,rfl⟩ := List.mem_map.mp used
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp inBands
      simp [band_discharged]
    simpa only [List.filter_false] using List.filter_congr (q := fun _ => false) marked
  simp only [quotient,demands,List.map_append,List.filter_append]
  rw [drop,List.nil_append,List.map_map]
  rfl

private theorem signedWiden_three {r : Clause Nat} (size : r.length = 3) :
    signedRow (widen (r.map demandOf)) = (r.relabel real).dedup := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals simp at size
  simp [signedRow,widen,demandOf,Clause.relabel,signed_rail,Prod.map]

private theorem owner_distinct_keeps {f : CNF Nat} {r : Clause Nat} (used : r ∈ f)
    (unique : (r.map Prod.fst).Nodup) (cap : Nat) : discharged (keys cap f,r.relabel real) = false := by
  have renames : ((r.relabel real).map Prod.fst).Nodup := by
    have injective : Function.Injective real := by intro x y eq; unfold real at eq; omega
    simpa [Clause.relabel,List.map_map,Function.comp_def,Prod.map] using unique.map (fun x y eq => injective eq)
  apply Bool.eq_false_iff.mpr
  intro removed
  rcases Bool.or_eq_true_iff.mp removed with missing | taut
  · obtain ⟨l,here,off⟩ := List.any_eq_true.mp missing
    obtain ⟨orig,seen,rfl⟩ := List.mem_map.mp here
    simp [Prod.map] at off
    exact off (Encoding.legal_key (cap := cap) used seen)
  · obtain ⟨l,here,reverse⟩ := List.any_eq_true.mp taut
    have eq := List.inj_on_of_nodup_map renames here (List.contains_iff_mem.mp reverse) rfl
    have sign := congrArg Prod.snd eq
    change l.2 = !l.2 at sign
    cases bit : l.2 <;> simp [bit] at sign

theorem compile_distinct_three (cap : Nat) {f : CNF Nat}
    (shape : ∀ r ∈ f,r.length = 3 ∧ (r.map Prod.fst).Nodup) : compile (prepare cap f) = some (f.relabel real) := by
  have row (r : Clause Nat) (used : r ∈ f) : signedRow (widen (r.map demandOf)) = r.relabel real := by
    obtain ⟨size,unique⟩ := shape r used
    have distinct : (r.relabel real).Nodup := by
      have pre : r.Nodup := List.Nodup.of_map Prod.fst unique
      exact pre.map fun x y eq => by
        have key := congrArg Prod.fst eq
        have bit := congrArg Prod.snd eq
        change x.2 = y.2 at bit
        apply Prod.ext _ bit
        change real x.1 = real y.1 at key
        unfold real at key
        omega
    rw [signedWiden_three size,List.dedup_eq_self.mpr distinct]
  have mapped : (f.map fun r => signedRow (widen (r.map demandOf))) = f.relabel real := List.map_congr_left row
  have clean : (f.relabel real).filter (fun r => !discharged (keys cap f,r)) = f.relabel real := by
    have keep (r : Clause Nat) (used : r ∈ f.relabel real) : (!discharged (keys cap f,r)) = true := by
      obtain ⟨orig,seen,rfl⟩ := List.mem_map.mp used
      simp [owner_distinct_keeps seen (shape orig seen).2 cap]
    simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) keep
  simp only [compile,prepare,boards_recognized,ite_true]
  change some (quotient (pairedKeys (prepare cap f),demands cap f)) = _
  rw [board_keys,quotient_body,mapped,clean]

private theorem realThree_of_distinct {f : CNF Nat} (shape : DistinctThree f) : ∀ r ∈ f,r.length = 3 ∧ (r.map Prod.fst).Nodup := by
  intro r used
  obtain ⟨width,card⟩ := shape.1 r used
  refine ⟨width,?_⟩
  let ls := r.map Prod.fst
  have h : ls.toFinset.card = 3 := card
  have sameSet : ls.dedup.toFinset = ls.toFinset := by ext x; simp
  have size : ls.dedup.length = ls.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup ls),sameSet,h]
    simp [ls,width]
  have eq := (List.dedup_sublist ls).eq_of_length size
  change ls.Nodup
  exact eq ▸ List.nodup_dedup ls

private theorem legalize_distinct {f : CNF Nat} (shape : DistinctThree f) : legalize f = f := by
  have legal := (admissible_iff f).mpr (fun r used => by rw [(shape.1 r used).1]; decide)
  simp [CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize,legal]

theorem distinct_image_residual (cap : Nat) {f : CNF Nat} (shape : DistinctThree f) :
    (Entry.recognize (Encoding.encode cap f)).bind compile = some (f.relabel real) := by
  rw [Encoding.encode,legalize_distinct shape,Encoding.rendered_recognizes,Option.bind_some]
  exact compile_distinct_three cap (realThree_of_distinct shape)

theorem distinct_image_undecided (cap : Nat) {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) :
    solveCNF cap (Encoding.encode cap f) = none := by
  have wide : fits (f.relabel real) ≠ true := by
    intro good
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have present : r.relabel real ∈ f.relabel real := List.mem_map_of_mem used
    have tooSmall : (r.relabel real).length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp good _ present)
    have width := (shape.1 r used).1
    simp [Clause.relabel,width] at tooSmall
  have source : compile (prepare cap f) = some (f.relabel real) := compile_distinct_three cap (realThree_of_distinct shape)
  have fresh : run (Encoding.encode cap f) = none := by
    simp [run,Encoding.encode,legalize_distinct shape,Encoding.rendered_recognizes,solve,source,wide]
  simp [solveCNF,fresh,Encoding.encode_undecided]

private theorem hard_nonempty (f : CNF Nat) : SupportBlindReduction.reduceThreeSAT f ≠ [] := by
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> simp [SupportBlindReduction.native,CNF.relabel,DistinctSupportPins.pins]

def hardEncode (cap : Nat) (f : CNF Nat) : CNF Nat := Encoding.encode cap (SupportBlindReduction.reduceThreeSAT f)

theorem hardEncode_poly (cap : Nat) : ComputableInPolyTime (hardEncode cap) encCNF encCNF :=
  (Encoding.encode_poly cap).comp SupportBlindReduction.reduceThreeSAT_poly

theorem hardEncode_exact (cap : Nat) (f : CNF Nat) : (hardEncode cap f).Satisfiable ↔ f ∈ ThreeSAT := by
  refine (Encoding.encode_exact cap _).trans ?_
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have short : ∀ r ∈ SupportBlindReduction.reduceThreeSAT f,r.length ≤ 3 := fun r used => (shape.1 r used).1.le
  have transfer := (SupportBlindReduction.reduceThreeSAT_correct f).symm
  change ((∀ r ∈ SupportBlindReduction.reduceThreeSAT f,r.length ≤ 3) ∧
      (SupportBlindReduction.reduceThreeSAT f).Satisfiable) ↔ f ∈ ThreeSAT
  rw [and_iff_right short]
  simpa only [SupportBlindReduction.DistinctSupportSAT,Set.mem_ofPred_eq,shape,true_and] using transfer

theorem hardEncode_undecided (cap : Nat) (f : CNF Nat) : solveCNF cap (hardEncode cap f) = none :=
  distinct_image_undecided cap (SupportBlindReduction.reduceThreeSAT_shape f) (hard_nonempty f)

abbrev Remainder (cap : Nat) := {f : CNF Nat // solveCNF cap f = none}

def encRemainder (cap : Nat) : Remainder cap ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def remainderSAT (cap : Nat) : Set (Remainder cap) := {f | f.val.Satisfiable}

def toRemainder (cap : Nat) (f : CNF Nat) : Remainder cap := ⟨hardEncode cap f,hardEncode_undecided cap f⟩

theorem remainder_reduction (cap : Nat) : PolyTimeReducible encCNF (encRemainder cap) ThreeSAT (remainderSAT cap) :=
  ⟨toRemainder cap,(hardEncode_poly cap).of_enc_eq (fun _ => rfl),fun f => (hardEncode_exact cap f).symm⟩

theorem remainder_complete (cap : Nat) : NPComplete (encRemainder cap) (remainderSAT cap) := by
  have read : ComputableInPolyTime (fun s : Remainder cap => s.val) (encRemainder cap) encCNF := by
    obtain ⟨d,b,program⟩ := (id' (encIn := encCNF)).exists_degree
    exact (program.restrict _).computableInPolyTime
  have back : PolyTimeReducible (encRemainder cap) encCNF (remainderSAT cap) SAT := ⟨Subtype.val,read,fun _ => Iff.rfl⟩
  exact ⟨back.mem_NP CookLevin.SAT_npComplete.1,ThreeSAT_npComplete.2.trans (remainder_reduction cap)⟩

theorem P_eq_NP_of_remainder_solver (cap : Nat) (answer : Remainder cap → Bool)
    (time : ComputableInPolyTime answer (encRemainder cap) encBool)
    (correct : ∀ f,answer f = true ↔ f.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (answer ∘ toRemainder cap)
    (time.comp ((hardEncode_poly cap).of_enc_eq (fun _ => rfl)))
    (fun f => (correct (toRemainder cap f)).trans (hardEncode_exact cap f)) enc

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient
