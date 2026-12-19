import ResidualSplitPathSeedBoundaryNecessity
import ResidualBinaryAutarkyHardnessNative
import ResidualSplitPathBranchAgreementNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BoundaryNecessity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encBits

def encInput : Input ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair C K)

private abbrev Q := encPair encInput W

private theorem source_poly : ComputableInPolyTime source C C := by
  have normal : ComputableInPolyTime normalized C C :=
    EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const CanonicalResidual.PairEraseSemantic.emptyCube)
  exact (cons' (const guardRow) CanonicalResidual.PairEraseSemantic.guarded_poly).comp normal

theorem image_poly : ComputableInPolyTime image C C :=
  Hardness.construct_poly.comp source_poly

theorem given_poly : ComputableInPolyTime given C K := by
  let flag := Hardness.flags_poly.comp (id'.prod (beq id' (const (encOut := N) 2)))
  exact (cons' (const 0) (listAppend' (const Hardness.pads)
    ((map flag).comp (CNF.computableInPolyTime_distinctVars N)))).comp source_poly

theorem build_poly : ComputableInPolyTime build C encInput :=
  (image_poly.prod given_poly).of_enc_eq (fun _ => rfl)

private theorem formula_poly : ComputableInPolyTime (fun p : Input => p.val.1) encInput C :=
  (fst C K).comp (ComputableInPolyTime.of_eq (f := Subtype.val) (fun _ => rfl))

def proposed (p : Input × List Bool) : Names := Hardness.certificateScope (p.1.val.1,p.2)

def verify (p : Input × List Bool) : Bool :=
  let d := proposed p
  (d.contains 0 && d.contains target) && passes p.1.val.1 d

private theorem proposed_live (p : Input × List Bool) : proposed p ⊆ p.1.val.1.distinctVars :=
  List.filter_sublist.subset

theorem verify_exact (p : Input × List Bool) :
    verify p = true ↔ SeedRegion p.1.val.1 (proposed p) ∧ target ∈ proposed p := by
  simp only [verify,SeedRegion,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨⟨root,member⟩,good⟩ => ⟨⟨root,proposed_live p,good⟩,member⟩,
    fun ⟨⟨root,_,good⟩,member⟩ => ⟨⟨root,member⟩,good⟩⟩

theorem verify_poly : ComputableInPolyTime verify Q B := by
  let f := formula_poly.comp (fst encInput W)
  let d := Hardness.certificateScope_poly.comp (f.prod (snd encInput W))
  exact bool_and' (bool_and' (contains d (const 0)) (contains d (const target))) (passes_poly.comp (f.prod d))

theorem verify_isVerifier : IsVerifier encInput Polynomial.X verify Languageᶜ := by
  classical
  refine IsVerifier.of_padding (fun q w _ hit => ?_) (fun q yes => ?_)
  · obtain ⟨valid,inside⟩ := (verify_exact (q,w)).mp hit
    exact fun forced => forced _ valid inside
  · change ¬ ForcedOutside q.val.1 at yes
    have enter : CanEnter q.val.1 := by
      by_contra no
      exact yes ((forced_iff_no_entry _).mpr no)
    obtain ⟨d,valid,member⟩ := enter
    let f := q.val.1
    let bits := f.vars.map d.contains
    have bound : f.vars.length ≤ (encInput q).length := by
      change f.vars.length ≤ (encPair C K (f,q.val.2)).length
      rw [length_encPair]
      change f.vars.length ≤ 2 * (C f).length + 1 + (K q.val.2).length
      have known : f.vars.length ≤ (C f).length := SAT.length_vars_le f
      omega
    refine ⟨bits,by simpa [bits] using bound,fun k => (verify_exact _).mpr ?_⟩
    let p := (q,bits ++ List.replicate k false)
    have same (v : Nat) : v ∈ proposed p ↔ v ∈ d := by
      change v ∈ f.distinctVars.filter (SAT.assignment f (bits ++ List.replicate k false)) ↔ _
      constructor
      · intro hv
        obtain ⟨active,test⟩ := List.mem_filter.mp hv
        have read := SAT.assignment_vars_map_append f d.contains (List.replicate k false)
          (CNF.mem_distinctVars.mp active)
        exact List.contains_iff_mem.mp (read.symm.trans test)
      · intro hv
        have active := valid.2.1 hv
        have read := SAT.assignment_vars_map_append f d.contains (List.replicate k false)
          (CNF.mem_distinctVars.mp active)
        exact List.mem_filter.mpr ⟨active,read.trans (List.contains_iff_mem.mpr hv)⟩
    exact ⟨⟨(same 0).mpr valid.1,proposed_live p,(Hardness.passes_congr same).trans valid.2.2⟩,
      (same target).mpr member⟩

theorem forced_coNPComplete : coNPComplete encInput Language := by
  have upper : Language ∈ coNP encInput :=
    mem_coNP.mpr (mem_NP.mpr ⟨_,_,verify_poly,verify_isVerifier⟩)
  have lower : PolyTimeReducible C encInput EUThreeSATᶜ Language :=
    ⟨build,build_poly,fun f => (build_exact f).symm⟩
  exact ⟨upper,EUThreeSAT_npHard.compl.trans lower⟩

theorem P_eq_NP_of_exact_boundary (check : Input → Bool) (time : ComputableInPolyTime check encInput B)
    (correct : ∀ p, check p = true ↔ p ∈ Language) {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  classical
  have eu : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !check (build f),bool_not.comp (time.comp build_poly),fun f => ?_⟩
    have no := (correct (build f)).trans (build_exact f)
    change f ∈ EUThreeSAT ↔ (!check (build f)) = true
    simpa [Bool.not_eq_true,Classical.not_not] using (not_congr no).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P eu enc

def reported (p : Input) : Bool :=
  (BranchAgreement.close (SeedBoundary.setup p.val.1) (0,true)).contains (BranchAgreement.ban target)

theorem reported_poly : ComputableInPolyTime reported encInput B :=
  contains (BranchAgreement.close_poly.comp ((SeedBoundary.setup_poly.comp formula_poly).prod (const (0,true))))
    (const (BranchAgreement.ban target))

theorem P_eq_NP_if_agreement_complete
    (complete : ∀ p, p ∈ Language → reported p = true) {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_exact_boundary reported reported_poly
    (fun p => ⟨fun hit => agreement_ban_sound p (List.contains_iff_mem.mp hit),complete p⟩) enc

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BoundaryNecessity
