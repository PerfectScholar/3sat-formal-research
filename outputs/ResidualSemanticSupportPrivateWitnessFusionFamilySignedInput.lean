import ResidualSemanticSupportPrivateWitnessFusionFamilySignedFixed
import ResidualSemanticSupportPrivateWitnessFusionFamilyInput
import ResidualSinglePairPivotNative
import ResidualPureSweepNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names)

set_option maxHeartbeats 2600000
set_option maxRecDepth 18500

def literals (i : Nat) : Nat → Clause Nat
  | 0 => [(0,true),(wire i 0,true),(wire i 1,true)]
  | 1 => [(0,false),(wire i 2,true),(wire i 3,true)]
  | 2 => [(wire i 0,false),(wire i 2,false),(wire i 4,true)]
  | _ => [(wire i 1,false),(wire i 3,false),(wire i 4,false)]

def clause (n r : Nat) : Clause Nat :=
  (literals (r/4) (r%4)).map (fun l => (label n l.1,l.2))

def input (n : Nat) : CNF Nat := (List.range (4*n)).map (clause n)

theorem clause_names (n r : Nat) : names (clause n r) = scope n r := by
  simp only [names,clause,scope,List.map_map,Function.comp_def]
  have small : r%4 < 4 := by omega
  generalize r%4 = j at small
  interval_cases j <;> rfl

theorem input_names (n : Nat) : (input n).map names = scopes n := by
  simp [input,scopes,List.map_map,Function.comp_def,clause_names]

theorem input_shape (n : Nat) : LinearTriples ((input n).map names) (width n) :=
  (input_names n).symm ▸ Family.shape n

theorem clause_width (n r : Nat) : (clause n r).length = 3 := by
  have sized : (names (clause n r)).length = (clause n r).length := List.length_map _
  rw [clause_names,scope_len] at sized
  exact sized.symm

theorem clause_at (n i j : Nat) (small : j < 4) :
    clause n (4*i+j) = (literals i j).map (fun l => (label n l.1,l.2)) := by
  have divided : (4*i+j)/4 = i := by omega
  have remainder : (4*i+j)%4 = j := by omega
  simp [clause,divided,remainder]

private theorem opposite_lit {i j : Nat} {l : Literal Nat} (small : j < 4)
    (seen : l ∈ literals i j) : ∃ k < 4, (l.1,!l.2) ∈ literals i k := by
  interval_cases j
  · simp only [literals,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact ⟨1,by decide,by simp [literals]⟩
    · exact ⟨2,by decide,by simp [literals]⟩
    · exact ⟨3,by decide,by simp [literals]⟩
  · simp only [literals,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact ⟨0,by decide,by simp [literals]⟩
    · exact ⟨2,by decide,by simp [literals]⟩
    · exact ⟨3,by decide,by simp [literals]⟩
  · simp only [literals,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact ⟨0,by decide,by simp [literals]⟩
    · exact ⟨1,by decide,by simp [literals]⟩
    · exact ⟨3,by decide,by simp [literals]⟩
  · simp only [literals,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact ⟨0,by decide,by simp [literals]⟩
    · exact ⟨1,by decide,by simp [literals]⟩
    · exact ⟨2,by decide,by simp [literals]⟩

theorem both_signs (n : Nat) : PureSweep.BothSigns (input n) := by
  intro v used b
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  by_cases same : b = s
  · exact ⟨clause n i,List.mem_map_of_mem hi,same.symm ▸ hl⟩
  · have negated : b = !s := by cases b <;> cases s <;> simp_all
    obtain ⟨l,live,eq⟩ := List.mem_map.mp hl
    have sign : l.2 = s := congrArg Prod.snd eq
    have name : label n l.1 = v := congrArg Prod.fst eq
    obtain ⟨k,small,opp⟩ := opposite_lit (by omega : i%4<4) live
    have index : 4*(i/4)+k < 4*n := by
      have lt := List.mem_range.mp hi
      omega
    refine ⟨clause n (4*(i/4)+k),List.mem_map_of_mem (List.mem_range.mpr index),?_⟩
    rw [clause_at n (i/4) k small]
    exact List.mem_map.mpr ⟨(l.1,!l.2),opp,by simp [name,sign,negated]⟩

theorem pure_fixed (n : Nat) : PureSweep.sweep (input n) = input n :=
  PureSweep.sweep_of_both (both_signs n)

theorem source_fixed (n : Nat) : Sparse.run (Join.fromCNF (input n)) = Join.fromCNF (input n) :=
  sparse_run_fixed (input_shape n)

theorem source_connected {n : Nat} {s t : Names} (hs : s ∈ (input n).map names)
    (ht : t ∈ (input n).map names) :
    ∃ a ∈ (input n).map names, ∃ b ∈ (input n).map names,
      Shares s a ∧ Shares a b ∧ Shares b t := by
  rw [input_names] at hs ht ⊢
  exact connected hs ht

private def assignment (n : Nat) (hub : Bool) (v : Nat) : Bool :=
  if v = label n 0 then hub else (v-label n 0)%5 == 1 || (v-label n 0)%5 == 4

private theorem model (n : Nat) (hub : Bool) : (input n).eval (assignment n hub) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  have position := clause_at n (i/4) (i%4) (by omega)
  have ident : 4*(i/4)+i%4 = i := by omega
  rw [ident] at position
  rw [position]
  apply (Clause.eval_eq_true_iff ..).mpr
  have w (j : Nat) (small : j < 5) :
      assignment n hub (label n (wire (i/4) j)) = ((j == 0) || (j == 3)) := by
    have sub : label n (wire (i/4) j)-label n 0 = wire (i/4) j := by simp [label]
    have away : label n (wire (i/4) j) ≠ label n 0 := fun eq => by
      have impossible := label_injective n eq
      unfold wire at impossible
      omega
    unfold assignment
    rw [ite_eq_right away,sub]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,beq_iff_eq,wire]
    omega
  have small : i%4 < 4 := by omega
  generalize i%4 = k at small
  interval_cases k
  · exact ⟨(label n (wire (i/4) 0),true),by simp [literals],by simpa using w 0 (by decide)⟩
  · exact ⟨(label n (wire (i/4) 3),true),by simp [literals],by simpa using w 3 (by decide)⟩
  · exact ⟨(label n (wire (i/4) 2),false),by simp [literals],by simpa using w 2 (by decide)⟩
  · exact ⟨(label n (wire (i/4) 1),false),by simp [literals],by simpa using w 1 (by decide)⟩

theorem source_model (n : Nat) : (input n).eval (assignment n false) = true := model n false

theorem anchor_extends (n : Nat) (b : Bool) :
    ∃ a : Nat → Bool, a (label n 0) = b ∧ (input n).eval a = true :=
  ⟨assignment n b,by simp [assignment],model n b⟩

theorem source_size (n : Nat) : (encCNF (input n)).length = (4*n)*(24*width n+31) := by
  have rowSize (r : Nat) (inside : r < 4*n) :
      (encList (encPair encNat encBool) (clause n r)).length = 12*width n+15 := by
    rw [length_encList]
    have each : (clause n r).map (fun l => 2*(encPair encNat encBool l).length+1) =
        (clause n r).map (fun _ => 4*width n+5) := by
      apply List.map_congr_left
      intro l live
      have hv : l.1 ∈ scope n r := by rw [← clause_names]; exact List.mem_map_of_mem live
      rw [length_encPair,scope_uniform inside l.1 hv,encBool_apply,List.length_singleton]
      omega
    rw [each,List.map_const',List.sum_replicate,clause_width,nsmul_eq_mul]
    omega
  change (encList (encList (encPair encNat encBool)) ((List.range (4*n)).map (clause n))).length = _
  rw [length_encList,List.map_map]
  have same : (List.range (4*n)).map ((fun c => 2*(encList (encPair encNat encBool) c).length+1) ∘ clause n) =
      (List.range (4*n)).map (fun _ => 24*width n+31) := by
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,rowSize r (List.mem_range.mp hr)]
    omega
  rw [same,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul]
  rfl

private theorem unique_local_sign {i j u v w : Nat} {b : Bool} (zero : w ≠ 0)
    (js : j < 4) (vs : v < 4) (l : (w,b) ∈ literals i j) (r : (w,b) ∈ literals u v) :
    i = u ∧ j = v := by
  cases b <;> interval_cases j <;> interval_cases v <;>
    simp [literals,wire,Prod.mk.injEq] at l r ⊢ <;> omega

theorem private_polarity_bound (n v : Nat) (b : Bool) (away : v ≠ label n 0) :
    SinglePairPivot.rowCount (input n) (v,b) ≤ 1 := by
  rw [SinglePairPivot.rowCount,input,List.countP_map,List.countP_eq_length_filter]
  let hits := (List.range (4*n)).filter (fun r => (clause n r).contains (v,b))
  change hits.length ≤ 1
  cases h : hits with
  | nil => simp
  | cons r tail =>
    have rLive : r ∈ hits := by simp [h]
    have atMost : ∀ q ∈ hits, q = r := by
      intro q hq
      have source {i : Nat} (hi : i ∈ hits) : ∃ w, label n w = v ∧ (w,b) ∈ literals (i/4) (i%4) := by
        have occurs := List.contains_iff_mem.mp (List.mem_filter.mp hi).2
        obtain ⟨⟨w,s⟩,found,eq⟩ := List.mem_map.mp occurs
        have sig : s = b := congrArg Prod.snd eq
        exact ⟨w,congrArg Prod.fst eq,sig ▸ found⟩
      obtain ⟨a,la,ha⟩ := source hq
      obtain ⟨c,lc,hc⟩ := source rLive
      have eq : a = c := label_injective n (la.trans lc.symm)
      subst c
      have nonzero : a ≠ 0 := by intro z; exact away (la.symm.trans (congrArg (label n) z))
      obtain ⟨group,slot⟩ := unique_local_sign nonzero (by omega) (by omega) ha hc
      omega
    have bound : hits.length ≤ [r].length := (List.nodup_range.filter _).length_le_of_subset
      (fun q hq => by simp [atMost q hq])
    simpa [h] using bound

theorem only_anchor_after_resolution (n v : Nat) (live : v ∈ (SinglePairPivot.prepare (input n)).vars) :
    v = label n 0 := by
  by_contra away
  exact SinglePairPivot.prepare_removes (input n) v (fun b => private_polarity_bound n v b away) live

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed
