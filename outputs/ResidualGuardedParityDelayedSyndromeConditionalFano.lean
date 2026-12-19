import ResidualGuardedParityDelayedSyndromeLearningMaskedCycle
import ResidualGuardedParityDelayedSyndromeConditionalFanoScan

/-! Each pair of Fano clauses occupies more than half of each one-bit slice. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open CanonicalResidual.NAE (fano)
open MaskedCycle (splice_guard splice_clusters splice_original splice_mix)

private def wxor (a b : Word) : Word :=
  ((BitVec.ofFin a : BitVec 8) ^^^ BitVec.ofFin b).toFin

private theorem bits_xor (a b : Word) (v : Nat) : bits (wxor a b) v = bits a v+bits b v := by
  change ((BitVec.ofFin a : BitVec 8) ^^^ BitVec.ofFin b).getLsbD v = _
  rw [BitVec.getLsbD_xor]
  rfl

private theorem restore (s x : Word) : wxor s (wxor s x) = x := by
  change ((BitVec.ofFin s : BitVec 8) ^^^ (BitVec.ofFin s ^^^ BitVec.ofFin x)).toFin = x
  simp [← BitVec.xor_assoc]

private theorem untranslate (desired a c : Word) :
    wxor (wxor a (wxor (wxor desired a) c)) c = desired := by
  let x : BitVec 8 := BitVec.ofFin a
  let y : BitVec 8 := BitVec.ofFin desired
  let z : BitVec 8 := BitVec.ofFin c
  have same : (x ^^^ ((y ^^^ x) ^^^ z)) ^^^ z = (y ^^^ (x ^^^ x)) ^^^ (z ^^^ z) := by ac_rfl
  change ((x ^^^ ((y ^^^ x) ^^^ z)) ^^^ z).toFin = desired
  rw [same]
  simp [y]

private theorem xor_witnesses (i j : Fin 15) (v : Fin 8) (desired : Word) :
    let samples := good i j v (bits desired v.val)
    ∃ a ∈ samples, ∃ b ∈ samples, ∃ c ∈ samples, wxor (wxor a b) c = desired := by
  let bit := bits desired v.val
  let samples := good i j v bit
  have large : 64 < samples.card := good_majority i j v bit
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < samples.card)
  have aBit : bits a v.val = bit := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  let δ := wxor desired a
  have δZero : bits δ v.val = false := by
    dsimp only [δ]
    rw [bits_xor,aBit]
    change bit+bit=false
    cases bit <;> decide
  let translated := samples.image (wxor δ)
  have equalCount : translated.card = samples.card :=
    Finset.card_image_of_injective _ (Function.LeftInverse.injective (restore δ))
  have subset : samples ∪ translated ⊆ slice v bit := by
    intro x hx
    rcases Finset.mem_union.mp hx with own | shifted
    · exact (Finset.mem_filter.mp own).1
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp shifted
      have cBit : bits c v.val = bit := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [bits_xor,δZero,cBit]
        exact zero_add bit⟩
  have cap := Finset.card_le_card subset
  rw [slice_card] at cap
  have count := Finset.card_inter_add_card_union samples translated
  rw [equalCount] at count
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < (samples ∩ translated).card)
  obtain ⟨own,shifted⟩ := Finset.mem_inter.mp hb
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp shifted
  exact ⟨a,ha,wxor δ c,own,c,hc,untranslate desired a c⟩

private def word (a : Assignment) : Word :=
  let bs := List.ofFn (fun i : Fin 8 => a i.val)
  let encoded : BitVec 8 := (BitVec.ofBoolListLE bs).cast (by simp [bs])
  encoded.toFin

private theorem word_bits (a : Assignment) {v : Nat} (small : v<8) : bits (word a) v = a v := by
  let bs := List.ofFn (fun i : Fin 8 => a i.val)
  have len : bs.length = 8 := by simp [bs]
  have bounded : v < bs.length := len ▸ small
  change ((BitVec.ofBoolListLE bs).cast len).getLsbD v = _
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bounded]
  exact List.getElem_ofFn (f := fun i : Fin 8 => a i.val) bounded

def scatter (w : Word) (outside : Assignment) : Assignment := fun i =>
  if i<8 then bits w i else outside i

theorem row_bounded : ∀ c ∈ fano ++ [neutral], ∀ l ∈ c, l.1 < 8 := by decide +kernel

theorem row_index {c : Clause Nat} (h : c ∈ fano ++ [neutral]) :
    ∃ i : Fin 15, row i = c := by
  obtain ⟨i,hi,entry⟩ := List.mem_iff_getElem.mp h
  have len : (fano ++ [neutral]).length = 15 := by decide
  refine ⟨⟨i,hi.trans_le len.le⟩,?_⟩
  unfold row
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,entry]
  rfl

private theorem covered {todo : CNF Nat} (sub : todo ⊆ fano) (few : todo.length≤2) :
    ∃ i j : Fin 15, ∀ c ∈ todo, c = row i ∨ c = row j := by
  obtain ⟨z,_⟩ := row_index (List.mem_append_right _ List.mem_cons_self)
  cases todo with
  | nil => exact ⟨z,z,by simp⟩
  | cons c tail =>
    obtain ⟨i,rfl⟩ := row_index (List.mem_append_left _ (sub List.mem_cons_self))
    cases tail with
    | nil => exact ⟨i,z,by simp⟩
    | cons d rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at few; omega)
      subst rest
      have hd : d ∈ fano := sub (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨j,rfl⟩ := row_index (List.mem_append_left _ hd)
      exact ⟨i,j,by simp⟩

theorem pair_spans_slice {todo : CNF Nat} (sub : todo ⊆ fano) (few : todo.length≤2)
    (v : Fin 8) (wanted : Assignment) :
    ∃ a b c : Assignment, (todo.eval a = true ∧ a v = wanted v) ∧
      (todo.eval b = true ∧ b v = wanted v) ∧ (todo.eval c = true ∧ c v = wanted v) ∧
      MaskedCycle.mix a b c = wanted := by
  obtain ⟨i,j,cover⟩ := covered sub few
  obtain ⟨x,hx,y,hy,z,hz,sum⟩ := xor_witnesses i j v (word wanted)
  have model (w : Word) (goodW : w ∈ good i j v (bits (word wanted) v.val)) :
      todo.eval (scatter w wanted) = true ∧ scatter w wanted v = wanted v := by
    obtain ⟨inSlice,first,second⟩ := Finset.mem_filter.mp goodW
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c hc
      obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((cover c hc).elim
        (fun h => h.symm ▸ first) (fun h => h.symm ▸ second))
      have small := row_bounded c (List.mem_append_left _ (sub hc)) l seen
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,by simpa only [scatter,ite_eq_left small] using yes⟩
    · rw [scatter,ite_eq_left v.isLt,(Finset.mem_filter.mp inSlice).2,word_bits wanted v.isLt]
  refine ⟨scatter x wanted,scatter y wanted,scatter z wanted,model x hx,model y hy,model z hz,?_⟩
  funext u
  by_cases under : u<8
  · simp only [MaskedCycle.mix,scatter,ite_eq_left under]
    rw [← bits_xor,← bits_xor,sum,word_bits wanted under]
  · simp only [MaskedCycle.mix,scatter,ite_eq_right under]
    cases wanted u <;> decide

private theorem fano_no_word : ∀ w : Word, fano.eval (bits w) = false := by decide +kernel

theorem fano_unsat : ¬ fano.Satisfiable := by
  rintro ⟨a,model⟩
  have asWord : fano.eval (bits (word a)) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
    have inside := row_bounded c (List.mem_append_left _ hc) l hl
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by rw [word_bits a inside]; exact yes⟩
  rw [fano_no_word] at asWord
  cases asWord

private theorem master_value (a : Assignment) (v : Nat) : lift a (master v) = a v := by
  change (if (2*v)%2=0 then a ((2*v)/2) else a (Symbolic.index (2*v))) = a v
  rw [ite_eq_left (by omega),show (2*v)/2 = v by omega]

theorem condition_coordinate (wanted : Assignment) (guard : (encode fano).1.Holds wanted) (v : Nat) :
    ∃ u : Fin 8, ∀ a : Assignment, a u = (wanted ∘ master) u → MaskedCycle.splice fano wanted a v = wanted v := by
  by_cases linked : v ∈ XORSAT.labels (encode fano).1
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp linked
    obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    have small := row_bounded p.1 (List.mem_append_left _ (List.fst_mem_of_mem_zipIdx hp)) l hl
    refine ⟨⟨l.1,small⟩,?_⟩
    intro a same
    have linkBit := (link_exact ..).mp (guard _ he)
    change v ∈ [master l.1,copy p.2 l.1] at hv
    rw [MaskedCycle.splice,ite_eq_left linked]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact (master_value a l.1).trans same
    · exact (lift_copy ..).trans (same.trans linkBit)
  · exact ⟨0,fun _ _ => ite_eq_right linked⟩

theorem affine_under_pin {cs : Body} (sub : cs ⊆ (encode fano).2) (few : cs.length≤2)
    (v : Nat) (b : Bool) (e : Eqn)
    (learn : ∀ a : Assignment, AffineSystem.Holds (pin (v,b)::(encode fano).1) a →
      Holds cs a → e.Holds a) (wanted : Assignment)
    (legal : AffineSystem.Holds (pin (v,b)::(encode fano).1) wanted) : e.Holds wanted := by
  have original : (encode fano).1.Holds wanted := fun r hr => legal r (List.mem_cons_of_mem _ hr)
  obtain ⟨todo,inFano,cap,model⟩ := cluster_subformula fano cs sub
  obtain ⟨u,valid⟩ := condition_coordinate wanted original v
  obtain ⟨a,b',c,ha,hb,hc,sum⟩ := pair_spans_slice inFano (cap.trans few) u (wanted ∘ master)
  have fact (z : Assignment) (sat : todo.eval z = true ∧ z u = (wanted ∘ master) u) :
      AffineSystem.Holds [e] (MaskedCycle.splice fano wanted z) := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have pinBit : (pin (v,b)).Holds (MaskedCycle.splice fano wanted z) := by
      apply (AffineClauseVolume.pin_holds ..).mpr
      exact (valid z sat.2).trans ((AffineClauseVolume.pin_holds ..).mp (legal _ List.mem_cons_self))
    have guard := splice_guard fano wanted z
    exact learn _ (by simpa only [AffineSystem.Holds,List.forall_mem_cons] using And.intro pinBit guard)
      (splice_clusters fano wanted z sub (model z sat.1))
  have combined := AffineWidthTwo.mix3 (fact a ha) (fact b' hb) (fact c hc)
  change AffineSystem.Holds [e] (MaskedCycle.mix (MaskedCycle.splice fano wanted a)
    (MaskedCycle.splice fano wanted b') (MaskedCycle.splice fano wanted c)) at combined
  rw [splice_mix,sum,splice_original fano wanted original] at combined
  exact combined e List.mem_cons_self

private theorem affine_unpinned {cs : Body} (sub : cs ⊆ (encode fano).2) (few : cs.length≤2)
    (e : Eqn) (learn : ∀ a : Assignment, (encode fano).1.Holds a → Holds cs a → e.Holds a)
    (wanted : Assignment) (legal : (encode fano).1.Holds wanted) : e.Holds wanted := by
  apply affine_under_pin sub few 0 (wanted 0) e
  · exact fun a h => learn a (fun r hr => h r (List.mem_cons_of_mem _ hr))
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact (AffineClauseVolume.pin_holds ..).mpr rfl
    · exact legal r old

attribute [local irreducible] Conditional.denies Learning.guard

private theorem no_denial (v : Nat) (b : Bool) :
    Conditional.denies 2 (encode fano).1 (encode fano).2 (pin (v,b)) = false := by
  let p := encode fano
  let H : Equations := pin (v,b)::p.1
  let w := lift (fun _ => b)
  have fixed (a : Assignment) : (Learning.guard 2 H p.2).Holds a ↔ H.Holds a :=
    Conditional.redundant_guard 2 H p.2
      (fun cs len sub e h a ha => affine_under_pin sub (by omega) v b e h a ha) a
  have base : H.Holds w := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact (AffineClauseVolume.pin_holds ..).mpr (by simp [w,lift])
    · exact lift_guard fano (fun _ => b) r old
  exact Bool.eq_false_iff.mpr (fun h => (Conditional.denies_exact ..).mp h ⟨w,(fixed w).mpr base⟩)

theorem fano_conditional_guard : Conditional.guard 2 (encode fano).1 (encode fano).2 = (encode fano).1 := by
  have none : ((Conditional.phases (encode fano).1 (encode fano).2).filter
      (Conditional.denies 2 (encode fano).1 (encode fano).2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨v,b,rfl⟩ := Conditional.phase_unary he
    exact fun applies => Bool.false_ne_true ((no_denial v b).symm.trans applies)
  unfold Conditional.guard Conditional.deductions
  rw [none]
  exact List.append_nil _

attribute [local irreducible] Target.probe Learning.probe Conditional.probe XORSAT.solve

theorem fano_target_none (H : Equations)
    (equiv : ∀ a, H.Holds a ↔ (encode fano).1.Holds a) :
    Target.probe H (encode fano).2 = none := by
  let p := encode fano
  let a := lift (fun _ => false)
  have base : p.1.Holds a := lift_guard fano _
  have live : XORSAT.solve (Target.context H p.2) = true := by
    apply (XORSAT.solve_eq_true_iff ..).mpr
    refine ⟨a,?_⟩
    intro e he
    rcases List.mem_append.mp he with old | learned
    · exact (equiv a).mpr base e old
    · obtain ⟨g,hg,keep⟩ := List.mem_flatMap.mp learned
      have sub : ([g] : Body) ⊆ p.2 := fun f hf => List.mem_singleton.mp hf ▸ hg
      exact affine_unpinned sub (by change 1≤2; decide) e
        (fun _ _ h => Target.common_holds (h _ List.mem_cons_self) e keep) a base
  have nonempty : (p.2.any (fun f => f.2.isEmpty)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨g,hg,empty⟩ := List.any_eq_true.mp found
    have sub : ([g] : Body) ⊆ p.2 := fun f hf => List.mem_singleton.mp hf ▸ hg
    obtain ⟨todo,includes,cap,model⟩ := cluster_subformula fano [g] sub
    obtain ⟨w,_,_,sat,_,_,_⟩ := pair_spans_slice includes (cap.trans (by change 1≤2; decide)) 0 (fun _ => false)
    obtain ⟨F,hF,_⟩ := model w sat.1 g List.mem_cons_self
    rw [List.isEmpty_iff.mp empty] at hF
    exact List.not_mem_nil hF
  change Target.probe H p.2 = none
  cases found : Target.probe H p.2 with
  | none => rfl
  | some bit =>
    exfalso
    cases bit
    · simp only [Target.probe,live,nonempty,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at found
      split at found <;> cases found
    · obtain ⟨w,guard,body⟩ := (Target.probe_exact _ _ found).mp rfl
      exact fano_unsat ((encode_exact fano).mp ⟨w,body,(equiv w).mp guard⟩)

theorem fano_conditional_none :
    Conditional.probe 2 (encode fano).1 (encode fano).2 = none := by
  rw [Conditional.probe,fano_conditional_guard]
  exact fano_target_none _ (fun _ => Iff.rfl)

theorem fano_unconditional_none :
    Learning.probe 2 (encode fano).1 (encode fano).2 = none := by
  unfold Learning.probe
  exact fano_target_none _ (Conditional.redundant_guard 2 (encode fano).1 (encode fano).2
    (fun cs len sub e h a ha => affine_unpinned sub (by omega) e h a ha))

private theorem unary_of_inconclusive (f : CNF Nat) (ready : AffinePropagationBarrier.admissible f = true)
    (unconditional : Learning.probe 2 (encode f).1 (encode f).2 = none)
    (conditional : Conditional.probe 2 (encode f).1 (encode f).2 = none) :
    unaryProbe (prepared f) = none := by
  simp only [unaryProbe,prepared,Barrier.prepare,ite_eq_left ready,unconditional,conditional]

theorem fano_unary_probe_none : unaryProbe (prepared fano) = none :=
  unary_of_inconclusive fano (by decide) fano_unconditional_none fano_conditional_none

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional.affine_under_pin
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional.fano_unary_probe_none
