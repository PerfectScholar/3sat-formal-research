import ResidualBinaryAutarkyHardness
import ResidualSplitPathBinaryAutarkyNative
import PvsNPNativeBridge

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (localRows)

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev K := encList N
private abbrev W := encBits
private abbrev Q := encPair C W

theorem flags_poly : ComputableInPolyTime (fun p : Lit => flags p.1 p.2) L N := by
  let scale := binary_mul' (const 2) (fst N B)
  exact binary_add' (binary_add' (const 4) scale) ((snd N B).ite (const 1) (const 0))

private theorem force_poly : ComputableInPolyTime force N R :=
  cons' (const (0,false)) (cons' (id'.prod (const true)) (const []))

private theorem choice_poly : ComputableInPolyTime choice N R := by
  have flag (b : Bool) : ComputableInPolyTime (fun v => (flags v b,true)) N L :=
    (flags_poly.comp (id'.prod (const b))).prod (const true)
  exact cons' (const (0,false)) (cons' (flag false) (cons' (flag true) (const [])))

private theorem falseFlag_poly : ComputableInPolyTime falseFlag L L :=
  (flags_poly.comp ((fst N B).prod (bool_not.comp (snd N B)))).prod (const true)

private theorem denial_poly : ComputableInPolyTime denial R R := by
  let distinct := AutarkyProfile.dedup_poly L
  let size := (length_list L).comp distinct
  let padding := listTakeWithInput (const (encOut := R) padLits) (unary_sub' (const 3) size)
  exact listAppend' ((map falseFlag_poly).comp distinct) padding

private theorem skeleton_poly : ComputableInPolyTime skeleton C C :=
  cons' (const [(0,true)]) (listAppend' (const (pads.map force))
    (listAppend' ((map choice_poly).comp (CNF.computableInPolyTime_distinctVars N)) (map denial_poly)))

private theorem supportRows_poly : ComputableInPolyTime supportRows N C := by
  have pos : ComputableInPolyTime (fun v => [(v,true)]) N R := cons' (id'.prod (const true)) (const [])
  have rule : ComputableInPolyTime (fun v => [(v,false),(0,true)]) N R :=
    cons' (id'.prod (const false)) (const [(0,true)])
  have own : ComputableInPolyTime (fun v => [[(v,true)],[(v,false),(0,true)]]) N C :=
    cons' pos (cons' rule (const []))
  exact ((beq id' (const 0)).ite (const []) own).of_enc_eq
    (fun v => by by_cases h : v = 0 <;> simp [supportRows,h])

theorem construct_poly : ComputableInPolyTime construct C C := by
  let rows := flatMapWithInput (f := fun (_ : CNF Nat) v => supportRows v) (CNF.computableInPolyTime_distinctVars N)
    (supportRows_poly.comp (snd C N))
  exact (listAppend' id' rows).comp skeleton_poly

private theorem narrow_poly : ComputableInPolyTime narrow C B := computableInPolyTime_all_length_le 3

theorem query_poly : ComputableInPolyTime query C C :=
  narrow_poly.ite construct_poly (const (construct [[]]))

theorem region_npHard : NPHard C Language := by
  have reduce : PolyTimeReducible C C ThreeSAT Language :=
    ⟨query,query_poly,fun f => ⟨fun sat => ⟨query_promise f,(query_exact f).mpr sat⟩,
      fun yes => (query_exact f).mp yes.2⟩⟩
  exact ThreeSAT_npHard.trans reduce

abbrev Input := {f : CNF Nat // Promise f}
def encInput : Input ↪ List Bool := (Function.Embedding.subtype Promise).trans C

theorem P_eq_NP_of_region_decider (solver : Input → Bool)
    (time : ComputableInPolyTime solver encInput B)
    (correct : ∀ f, solver f = true ↔ ExistsRegion f.val)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let build (f : CNF Nat) : Input := ⟨query f,query_promise f⟩
  have steps : ComputableInPolyTime build C encInput := query_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ build) (time.comp steps) _ enc
  intro f
  exact (correct (build f)).trans (query_exact f)

def certificateScope (p : CNF Nat × List Bool) : List Nat :=
  p.1.distinctVars.filter (SAT.assignment p.1 p.2)

def horn (f : CNF Nat) : Bool :=
  f.all fun r => decide ((r.filter fun l => !l.2).length ≤ 1)

def distinctNames (f : CNF Nat) : Bool :=
  f.all fun r => ((r.map Prod.fst).dedup.length == r.length)

def promiseCheck (f : CNF Nat) : Bool :=
  narrow f && (distinctNames f && (horn f && f.eval (fun _ => true)))

def verifier (p : CNF Nat × List Bool) : Bool :=
  promiseCheck p.1 && (!(certificateScope p).isEmpty && passes p.1 (certificateScope p))

theorem promise_exact {f : CNF Nat} : promiseCheck f = true ↔ Promise f := by
  have row (r : Row) : (r.map Prod.fst).dedup.length = r.length ↔ (r.map Prod.fst).Nodup := by
    constructor
    · intro length
      exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length
        (length.trans (List.length_map ..).symm))
    · intro distinct
      rw [List.dedup_eq_self.mpr distinct,List.length_map]
  simp [promiseCheck,Promise,narrow,horn,distinctNames,Bool.and_eq_true,List.all_eq_true,row]

theorem certificateScope_poly : ComputableInPolyTime certificateScope Q K :=
  filterWithInput (test := fun (p : CNF Nat × List Bool) v => SAT.assignment p.1 p.2 v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C W)) SAT.computableInPolyTime_assignment

private theorem horn_poly : ComputableInPolyTime horn C B := by
  have keep : ComputableInPolyTime (fun r : Row => r.filter (fun l => !l.2)) R R :=
    filterWithInput (test := fun (_ : Row) (l : Lit) => !l.2) id' (bool_not.comp (snd R L).snd')
  let count := (length_list L).comp keep
  exact allWithInput (test := fun (_ : CNF Nat) r => decide ((r.filter fun l => !l.2).length ≤ 1))
    id' ((unary_le' count (const 1)).comp (snd C R))

private theorem distinctNames_poly : ComputableInPolyTime distinctNames C B := by
  let count := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp (map (fst N B)))
  have check := beq count (length_list L)
  exact allWithInput (test := fun (_ : CNF Nat) r => (r.map Prod.fst).dedup.length == r.length)
    id' (check.comp (snd C R))

private theorem promiseCheck_poly : ComputableInPolyTime promiseCheck C B := by
  have eval : ComputableInPolyTime (fun f : CNF Nat => f.eval (fun _ => true)) C B :=
    CNF.computableInPolyTime_eval (encV := N) id' (const true)
  exact bool_and' narrow_poly (bool_and' distinctNames_poly (bool_and' horn_poly eval))

theorem verifier_poly : ComputableInPolyTime verifier Q B :=
  bool_and' (promiseCheck_poly.comp (fst C W))
    (bool_and' (bool_not.comp ((listIsEmpty' N).comp certificateScope_poly))
      (passes_poly.comp ((fst C W).prod certificateScope_poly)))

theorem passes_congr {f : CNF Nat} {a b : List Nat}
    (same : ∀ v, v ∈ a ↔ v ∈ b) : passes f a = passes f b := by
  have touch : localRows f a = localRows f b := by
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.mpr
    rw [TwoTerminal.touches_iff,TwoTerminal.touches_iff]
    exact exists_congr fun l => and_congr_right fun _ => same l.1
  have filters (r : Row) : trim a r = trim b r := by
    apply List.filter_congr
    intro l _
    exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans ((same l.1).trans List.contains_iff_mem.symm))
  have bodies : body f a = body f b := by
    rw [body,body,touch]
    exact List.map_congr_left fun r _ => filters r
  simp [passes,bodies]

private theorem verifier_exact {p : CNF Nat × List Bool} :
    verifier p = true ↔ Promise p.1 ∧ certificateScope p ≠ [] ∧ passes p.1 (certificateScope p) = true := by
  simp [verifier,Bool.and_eq_true,promise_exact,← Bool.not_eq_true]

theorem verifier_isVerifier : IsVerifier C Polynomial.X verifier Language := by
  refine IsVerifier.of_padding (fun f w _ good => ?_) (fun f h => ?_)
  · obtain ⟨prom,nonempty,works⟩ := verifier_exact.mp good
    exact ⟨prom,certificateScope (f,w),nonempty,List.filter_sublist.subset,works⟩
  · obtain ⟨prom,scope,nonempty,live,works⟩ := h
    let bits := f.vars.map scope.contains
    refine ⟨bits,by simpa [bits] using SAT.length_vars_le f,fun k => verifier_exact.mpr ⟨prom,?_,?_⟩⟩
    · intro empty
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
      have active := live hv
      have read := SAT.assignment_vars_map_append f scope.contains (List.replicate k false)
        (CNF.mem_distinctVars.mp active)
      have found : v ∈ certificateScope (f,bits ++ List.replicate k false) :=
        List.mem_filter.mpr ⟨active,read.trans (List.contains_iff_mem.mpr hv)⟩
      exact List.not_mem_nil (empty ▸ found)
    · have same (v : Nat) : v ∈ certificateScope (f,bits ++ List.replicate k false) ↔ v ∈ scope := by
        constructor
        · intro hv
          obtain ⟨active,test⟩ := List.mem_filter.mp hv
          have read := SAT.assignment_vars_map_append f scope.contains (List.replicate k false)
            (CNF.mem_distinctVars.mp active)
          exact List.contains_iff_mem.mp (read.symm.trans test)
        · intro hv
          have active := live hv
          have read := SAT.assignment_vars_map_append f scope.contains (List.replicate k false)
            (CNF.mem_distinctVars.mp active)
          exact List.mem_filter.mpr ⟨active,read.trans (List.contains_iff_mem.mpr hv)⟩
      simpa only [passes_congr same] using works

theorem region_npComplete : NPComplete C Language :=
  ⟨⟨Polynomial.X,verifier,verifier_poly,verifier_isVerifier⟩,region_npHard⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.Hardness
