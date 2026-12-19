import ResidualScopeGuardManyChainsNative
import ResidualScopeGuardAnchorChainNative

/-! Check the supplied chain partition without solving the resulting constraint system. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (links)

def within (r s : List Nat) : Bool := r.all s.contains

def mixed (r s t : List Nat) : Bool :=
  (decide (s.length = 1) && decide (t.length = 2)) &&
    (within r (s ++ t) && decide ((r.filter s.contains).length = 1))

def localTest (ss : List (List Nat)) (r : List Nat) : Bool :=
  ss.any (within r) || ss.any (fun s => ss.any (mixed r s))

def chainTest (f : CNF Nat) (c : Clause Nat) : Bool :=
  (decide (c.length = 1) || decide (c.length = 2)) && (links c).all f.contains

def shapeBody (p : Instance) (ss : List (List Nat)) (ns : List Nat) : Bool :=
  (p.1.all fun r => decide (r.length ≤ 3)) &&
  (p.2.all (chainTest p.1) &&
  (decide (ns.dedup.length = ns.length) &&
  (within p.1.distinctVars ns && p.1.all (fun r => localTest ss (names r)))))

def shapeCheck (p : Instance) : Bool :=
  let ss := p.2.map names
  shapeBody p ss ss.flatten

theorem within_exact (r s : List Nat) : within r s = true ↔ r ⊆ s := by
  simp [within,List.all_eq_true,List.subset_def]

theorem localTest_exact (cs : CNF Nat) (r : Clause Nat) : localTest (cs.map names) (names r) = true ↔ Local cs r := by
  simp only [Local,localTest,Bool.or_eq_true,List.any_eq_true,within_exact,mixed,
    Bool.and_eq_true,decide_eq_true_eq,List.countP_eq_length_filter,and_assoc]
  constructor
  · rintro (⟨vs,used,sub⟩ | ⟨vs,seen,ws,seen',one,two,sub,count⟩)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
      exact Or.inl ⟨c,hc,sub⟩
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp seen'
      exact Or.inr ⟨s,hs,t,ht,by simpa [names] using one,by simpa [names] using two,sub,count⟩
  · rintro (⟨c,hc,sub⟩ | ⟨s,hs,t,ht,one,two,sub,count⟩)
    · exact Or.inl ⟨names c,List.mem_map_of_mem hc,sub⟩
    · exact Or.inr ⟨names s,List.mem_map_of_mem hs,names t,List.mem_map_of_mem ht,
        by simpa [names] using one,by simpa [names] using two,sub,count⟩

theorem shapeCheck_exact (p : Instance) : shapeCheck p = true ↔ Shape p := by
  have flattenNames : (p.2.map names).flatten = p.2.flatMap names := by
    rw [List.flatten_eq_flatMap,List.flatMap_map]
    rfl
  have flags (c : Clause Nat) : chainTest p.1 c = true ↔
      (c.length = 1 ∨ c.length = 2) ∧ links c ⊆ p.1 := by
    simp [chainTest,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.subset_def]
  have unique (ns : List Nat) : ns.dedup.length = ns.length ↔ ns.Nodup :=
    ⟨fun h => ((List.dedup_sublist ns).eq_of_length h) ▸ List.nodup_dedup ns,
      fun h => congrArg List.length (List.dedup_eq_self.mpr h)⟩
  simp only [shapeCheck,shapeBody,flattenNames,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    flags,unique,within_exact,localTest_exact]
  exact ⟨fun ⟨w,c,nd,vs,r⟩ => ⟨w,fun a h => (c a h).1,nd,vs,fun a h => (c a h).2,r⟩,
    fun q => ⟨q.width,fun a h => ⟨q.chain_lengths a h,q.links_present a h⟩,q.disjoint,q.covers,q.row_local⟩⟩

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev W := encList V
private abbrev Q := encInstance

private theorem names_poly : ComputableInPolyTime names R V := map (fst N B)

private theorem within_poly : ComputableInPolyTime (fun p : List Nat × List Nat => within p.1 p.2)
    (encPair V V) B := by
  let A := encPair V V
  exact allWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v)
    (fst V V) (contains (fst A N).snd' (snd A N))

private theorem mixed_poly : ComputableInPolyTime (fun p : List Nat × (List Nat × List Nat) => mixed p.1 p.2.1 p.2.2)
    (encPair V (encPair V V)) B := by
  let A := encPair V (encPair V V)
  let r := fst V (encPair V V)
  let s := (snd V (encPair V V)).fst'
  let t := (snd V (encPair V V)).snd'
  let len := length_list N
  have one := decide_eq' (len.comp s) (const 1)
  have two := decide_eq' (len.comp t) (const 2)
  have subset := within_poly.comp (r.prod (listAppend' s t))
  have members := filterWithInput (test := fun (p : List Nat × (List Nat × List Nat)) v => p.2.1.contains v)
    r (contains (s.comp (fst A N)) (snd A N))
  exact bool_and' (bool_and' one two) (bool_and' subset (decide_eq' (len.comp members) (const 1)))

private theorem localTest_poly : ComputableInPolyTime (fun p : List (List Nat) × List Nat => localTest p.1 p.2)
    (encPair W V) B := by
  let A := encPair W V
  let X := encPair A V
  let input := fst X V
  have mono := anyWithInput (test := fun (p : List (List Nat) × List Nat) s => within p.2 s)
    (fst W V) (within_poly.comp ((fst A V).snd'.prod (snd A V)))
  have two := anyWithInput (test := fun (p : (List (List Nat) × List Nat) × List Nat) t => mixed p.1.2 p.2 t)
    (fst A V).fst' (mixed_poly.comp (input.fst'.snd'.prod (input.snd'.prod (snd X V))))
  have bipartite := anyWithInput (test := fun (p : List (List Nat) × List Nat) s => p.1.any (mixed p.2 s)) (fst W V) two
  exact bool_or' mono bipartite

private theorem chainTest_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => chainTest p.1 p.2)
    (encPair C R) B := by
  let A := encPair C R
  have num := (length_list L).comp (snd C R)
  have len := bool_or' (decide_eq' num (const 1)) (decide_eq' num (const 2))
  have tests := allWithInput (test := fun (p : CNF Nat × Clause Nat) r => p.1.contains r)
    (GuardAnchorChain.links_poly.comp (snd C R)) (contains (fst A R).fst' (snd A R))
  exact bool_and' len tests

set_option maxHeartbeats 750000 in
theorem shapeCheck_poly : ComputableInPolyTime shapeCheck Q B := by
  let A := encPair Q (encPair W V)
  let src := fst Q (encPair W V)
  let ss := (snd Q (encPair W V)).fst'
  let ns := (snd Q (encPair W V)).snd'
  have width := (computableInPolyTime_all_length_le 3).comp src.fst'
  let raw := fst A R
  let row := snd A R
  have checkLinks := allWithInput (test := fun (p : Instance × (List (List Nat) × List Nat)) c => chainTest p.1.1 c)
    src.snd' (chainTest_poly.comp (raw.fst'.fst'.prod row))
  have unique := decide_eq' ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp ns)) ((length_list N).comp ns)
  have cover := within_poly.comp (((CNF.computableInPolyTime_distinctVars N).comp src.fst').prod ns)
  have localRows := allWithInput (test := fun (p : Instance × (List (List Nat) × List Nat)) r => localTest p.2.1 (names r))
    src.fst' (localTest_poly.comp (raw.snd'.fst'.prod (names_poly.comp row)))
  have checks := bool_and' width (bool_and' checkLinks (bool_and' unique (bool_and' cover localRows)))
  have build := (id' (encIn := W)).prod (flatten N)
  have support := build.comp ((map names_poly).comp (snd C C))
  exact checks.comp (id'.prod support)

theorem language_npComplete : NPComplete encInstance Language := by
  have back : PolyTimeReducible encInstance encCNF Language ThreeSAT := by
    refine ⟨fun p => if shapeCheck p then p.1 else ([[]] : CNF Nat),shapeCheck_poly.ite (fst C C) (const [[]]),?_⟩
    intro p
    change (Shape p ∧ p.1.Satisfiable) ↔ (if shapeCheck p then p.1 else ([[]] : CNF Nat)) ∈ ThreeSAT
    cases test : shapeCheck p with
    | false =>
      have fail : ¬ Shape p := fun h => Bool.false_ne_true (test.symm.trans ((shapeCheck_exact p).mpr h))
      simp [fail,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
    | true =>
      have shape := (shapeCheck_exact p).mp test
      change (Shape p ∧ p.1.Satisfiable) ↔ ((∀ r ∈ p.1, r.length ≤ 3) ∧ p.1.Satisfiable)
      exact ⟨fun h => ⟨h.1.width,h.2⟩,fun h => ⟨shape,h.2⟩⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,language_npHard⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains
