import ResidualSignedPacketClosureNative
import ResidualPhaseRelativeBorderClauseRefutationUniformHardness
import ResidualChoiceAffinePairNAEBarrier

/-! Exact ternary clauses with a common sign in each row survive this closure. -/
namespace CanonicalResidual.SignedPacket.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (UniformTernary)
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ProjectionWidth
open ProjectionWidth.AffinePairSaturation.NAEBarrier (edge_empty assignmentAt_nil)
open ProjectionWidth.RelativeBorder.ClauseRefutation (UniformInput UniformSAT encUniform uniformSAT_npComplete)

set_option maxHeartbeats 1000000

private theorem covers_rejects_mixed {f g : CNF Nat} (shape : UniformTernary f) {r : Row}
    (used : r ∈ g) {p q : Lit} (hp : p ∈ r) (hq : q ∈ r) (mixed : p.2 ≠ q.2) :
    covers (f,g) = false := by
  apply Bool.eq_false_iff.mpr
  intro coversAll
  obtain ⟨s,hs,matchRow⟩ := List.any_eq_true.mp (List.all_eq_true.mp coversAll r used)
  change (r.all s.contains && s.all r.contains) = true at matchRow
  have included : r ⊆ s := by
    intro x hx
    have includedLits := (Bool.and_eq_true_iff.mp matchRow).1
    exact List.contains_iff_mem.mp (List.all_eq_true.mp includedLits x hx)
  obtain ⟨sign,hsign⟩ := (shape s hs).2.2
  exact mixed ((hsign _ (included hp)).trans (hsign _ (included hq)).symm)

private theorem flip_ne_of_same {p q : Lit} (same : p.2 = q.2) : p.2 ≠ (Unate.flip q).2 := by
  cases bit : q.2 <;> simp [Unate.flip,same,bit]

private theorem four_rejects {f : CNF Nat} (shape : UniformTernary f) {p q r : Lit}
    (same : p.2 = r.2) : covers (f,four p q r) = false :=
  covers_rejects_mixed shape (p := p) (q := Unate.flip r) (by simp [four] : [p,q,Unate.flip r] ∈ four p q r)
    (by simp) (by simp) (flip_ne_of_same same)

private theorem two_rejects {f : CNF Nat} (shape : UniformTernary f) {p q r : Lit}
    (same : p.2 = r.2) : covers (f,two p q r) = false :=
  covers_rejects_mixed shape (p := p) (q := Unate.flip r) (by simp [two] : [p,q,Unate.flip r] ∈ two p q r)
    (by simp) (by simp) (flip_ne_of_same same)

theorem uniform_packet_unavailable {f : CNF Nat} (shape : UniformTernary f) {r : Row}
    (used : r ∈ f) {p : Packet} (offered : p ∈ catalog r) : covers (f,p.2) = false := by
  obtain ⟨_,_,b,sign⟩ := shape r used
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [catalog,packets] at offered
  have xz : x.2 = z.2 := (sign x (by simp)).trans (sign z (by simp)).symm
  have yz : y.2 = z.2 := (sign y (by simp)).trans (sign z (by simp)).symm
  have xy : x.2 = y.2 := xz.trans yz.symm
  rcases offered with rfl | rfl | rfl | rfl | rfl | rfl
  · exact four_rejects shape xz
  · exact four_rejects shape yz
  · exact four_rejects shape yz.symm
  · exact two_rejects shape xz
  · exact two_rejects shape xy
  · exact two_rejects shape xy.symm

theorem uniform_sweep_fixed {f : CNF Nat} (shape : UniformTernary f) : sweep f = f := by
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r hr
  have missing : (catalog r).find? (fun p => covers (f,p.2)) = none :=
    List.find?_eq_none.mpr (fun _ used => by simp [uniform_packet_unavailable shape hr used])
  simp [shorten,missing]

private theorem uniform_dedup {f : CNF Nat} (shape : UniformTernary f) : UniformTernary f.dedup :=
  fun r used => shape r (List.mem_dedup.mp used)

theorem uniform_quotient_only_dedups {f : CNF Nat} (shape : UniformTernary f) :
    BinaryQuotient.prepare f = f.dedup := by
  have rename : SignedPropagationSubstitution.rename (HornPair.assignmentAt f []) = id := by
    funext l
    rcases l with ⟨v,b⟩
    simp [SignedPropagationSubstitution.rename,assignmentAt_nil,SignedPropagationSubstitution.signedValue]
  have retained : ∀ r ∈ f, !SignedPropagationSubstitution.tautology r = true := by
    intro r used
    obtain ⟨b,sign⟩ := (shape r used).2.2
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro taut
    obtain ⟨⟨v,d⟩,hd,opposite⟩ := List.any_eq_true.mp taut
    have first := sign (v,d) hd
    have second := sign _ (List.contains_iff_mem.mp opposite)
    change (!d) = b at second
    cases d <;> simp_all
  have quotient : HornPair.quotientWith f [] = f := by
    simpa [HornPair.quotientWith,SignedPropagationSubstitution.rewrite,rename] using
      (List.filter_eq_self.mpr retained)
  have clean : HornPair.clean f = f := by
    unfold HornPair.clean
    conv_rhs => rw [← List.map_id f]
    exact List.map_congr_left fun r hr => List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (shape r hr).2.1)
  simp [BinaryQuotient.prepare,BinaryQuotient.contract,edge_empty (fun r hr => (shape r hr).1),quotient,clean]

theorem uniform_advance_fixed {f : CNF Nat} (shape : UniformTernary f) : advance f = f :=
  (fixed_exact f).mpr ⟨edge_empty (fun r hr => (shape r hr).1),uniform_sweep_fixed shape⟩

theorem uniform_finish_only_dedups {f : CNF Nat} (shape : UniformTernary f) :
    finish f = f.dedup := by
  rw [finish,setup,uniform_quotient_only_dedups shape,uniform_sweep_fixed (uniform_dedup shape),
    Function.iterate_fixed (uniform_advance_fixed (uniform_dedup shape))]

theorem uniform_nonempty_declines {f : CNF Nat} (shape : UniformTernary f) (nonempty : f ≠ []) :
    solve f = none := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
  have wide : ClauseMinimum.narrow f.dedup ≠ true := by
    intro small
    have bound := (ClauseMinimum.narrow_exact _).mp small r (List.mem_dedup.mpr hr)
    rw [(shape r hr).1] at bound
    omega
  simp [solve,uniform_finish_only_dedups shape,decideNarrow,wide]

abbrev FixedThreeInput :=
  {f : CNF Nat // (∀ r ∈ f, r.length = 3) ∧ finish f = f}

def encFixedThree : FixedThreeInput ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def FixedThreeSAT : Set FixedThreeInput := {f | f.val.Satisfiable}

private def forget (f : FixedThreeInput) : CNF Nat := f.val

private theorem forget_poly : ComputableInPolyTime forget encFixedThree encCNF := by
  obtain ⟨_,_,machine⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
  exact (machine.restrict _).computableInPolyTime

theorem uniform_value_poly : ComputableInPolyTime (fun f : UniformInput => f.val) encUniform encCNF := by
  obtain ⟨_,_,code⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
  exact (code.restrict _).computableInPolyTime

private def toFixed (f : UniformInput) : FixedThreeInput :=
  ⟨f.val.dedup,(fun r hr => (uniform_dedup f.property r hr).1),
    (uniform_finish_only_dedups (uniform_dedup f.property)).trans
      (List.dedup_eq_self.mpr (List.nodup_dedup _))⟩

theorem fixedThree_npComplete : NPComplete encFixedThree FixedThreeSAT := by
  have forward : PolyTimeReducible encUniform encFixedThree UniformSAT FixedThreeSAT :=
    ⟨toFixed,(AutarkyProfile.uniqueRows_poly.comp uniform_value_poly).of_enc_eq (fun _ => rfl),
      fun f => (PairComponents.Barrier.dedup_sat f.val).symm⟩
  have back : PolyTimeReducible encFixedThree encCNF FixedThreeSAT ThreeSAT := by
    refine ⟨forget,forget_poly,?_⟩
    intro f
    exact ⟨fun h => ⟨fun r hr => (f.property.1 r hr).le,h⟩,And.right⟩
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,uniformSAT_npComplete.2.trans forward⟩

theorem P_eq_NP_of_fixedThree_solver (ask : FixedThreeInput → Bool)
    (native : ComputableInPolyTime ask encFixedThree encBool)
    (correct : ∀ f, ask f = true ↔ f.val.Satisfiable)
    {A : Type} (encoding : A ↪ List Bool) : P encoding = NP encoding :=
  fixedThree_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) encoding

end CanonicalResidual.SignedPacket.Closure
