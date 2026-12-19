import ResidualChoiceFrontierTablesNative
import ResidualChoiceTernaryTableExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables

open Cslib.Logic.PL

def asTernary (p : Ternary.Boundary) (code : Choice → Value) (entries : List Ternary.Entry) : Table :=
  ([p.1.2,p.2.1.2,p.2.2.2],entries.map fun e => [code e.1,code e.2.1,code e.2.2])

theorem asTernary_exact (p : Ternary.Boundary) (code : Choice → Value)
    (entries : List Ternary.Entry) (a : Assignment) :
    eval (asTernary p code entries) a = true ↔
      ∃ e ∈ entries, code e.1 = a p.1.2 ∧ code e.2.1 = a p.2.1.2 ∧ code e.2.2 = a p.2.2.2 := by
  simp [eval,asTernary,List.mem_map]

namespace Examples

def gate (j : Nat) : Table :=
  ([0,j,j+1],[
    [some false,some false,some false],
    [some false,some true,some true],
    [some true,some false,some true],
    [some true,some true,some false]])

def last (j : Nat) (b : Bool) : Table := ([j],[[some b]])

def first : Table := ([0,1],[[some true,some false]])

def chainFrom (b : Bool) : Nat → Nat → Network
  | 0,j => [last j b]
  | n+1,j => gate j :: chainFrom b n (j+1)

def chain (n : Nat) (b : Bool) : Network := first :: chainFrom b n 1

private theorem limited_names {n j v : Nat} {b : Bool} (used : v ∈ names (chainFrom b n j)) : v = 0 ∨ j ≤ v := by
  induction n generalizing j with
  | zero =>
    obtain ⟨t,ht,hv⟩ := mem_names.mp used
    cases List.mem_singleton.mp ht
    have eq : v = j := List.mem_singleton.mp hv
    omega
  | succ n ih =>
    obtain ⟨t,ht,hv⟩ := mem_names.mp used
    rcases List.mem_cons.mp ht with rfl | rest
    · simp [gate] at hv
      omega
    · have old := ih (j := j+1) (mem_names.mpr ⟨t,rest,hv⟩)
      omega

private theorem finishable {n j : Nat} {front : Table} (pos : 0 < j) (b : Bool)
    (door : front.1 ⊆ [0,j]) : ∃ out, collect 2 front (chainFrom b n j) = some out := by
  induction n generalizing j front with
  | zero =>
    let p : Step := (front,last j b,[])
    have scopeBound : (scope p).length ≤ 2 := by
      have sub : scope p ⊆ [0,j] := by
        intro v hv
        rcases mem_scope.mp hv with old | new
        · exact door old
        · exact List.mem_cons_of_mem _ new
      exact (List.nodup_dedup _).length_le_of_subset sub
    have nothing : kept p = [] := List.eq_nil_of_subset_nil (fun _ h => (mem_kept.mp h).2)
    have fit : permits 2 p = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (scopeBound.trans (by decide)),by simp [nothing]⟩
    refine ⟨reduce 2 p,?_⟩
    change collect 2 front (last j b :: []) = some (reduce 2 p)
    rw [collect_cons]
    change (step 2 p).bind (fun t => collect 2 t []) = some (reduce 2 p)
    simp only [step,fit,ite_true,Option.bind_some]
    rfl
  | succ n ih =>
    let rest := chainFrom b n (j+1)
    let p : Step := (front,gate j,names rest)
    have all : scope p ⊆ [0,j,j+1] := by
      intro v hv
      rcases mem_scope.mp hv with old | current
      · have h := door old
        simp at h ⊢
        exact h.elim Or.inl (fun equal => Or.inr (Or.inl equal))
      · exact current
    have next : kept p ⊆ [0,j+1] := by
      intro v hv
      have nearby := all (mem_kept.mp hv).1
      have future := limited_names (mem_kept.mp hv).2
      simp at nearby ⊢
      omega
    have scopeBound : (scope p).length ≤ 3 := (List.nodup_dedup _).length_le_of_subset all
    have keepBound : (kept p).length ≤ 2 := ((List.nodup_dedup _).filter _).length_le_of_subset next
    have fit : permits 2 p = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (scopeBound.trans (by decide)),decide_eq_true keepBound⟩
    obtain ⟨out,done⟩ := ih (front := reduce 2 p) (j := j+1) (by omega) next
    refine ⟨out,?_⟩
    change collect 2 front (gate j :: rest) = some out
    rw [collect_cons]
    change (step 2 p).bind (fun t => collect 2 t rest) = some out
    simpa only [step,fit,ite_true,Option.bind_some] using done

theorem chain_finishes (n : Nat) (b : Bool) : ∃ out, decideTables 2 (chain n b) = some out := by
  let rest := chainFrom b n 1
  let p : Step := (unit,first,names rest)
  have visible : scope p ⊆ [0,1] := by
    intro v hv
    rcases mem_scope.mp hv with nope | keep
    · exact (List.not_mem_nil nope).elim
    · exact keep
  have small : (scope p).length ≤ 2 := (List.nodup_dedup _).length_le_of_subset visible
  have keep : (kept p).length ≤ 2 := List.length_filter_le ..
    |>.trans small
  have fit : permits 2 p = true := Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (small.trans (by decide)),decide_eq_true keep⟩
  obtain ⟨final,done⟩ := finishable (front := reduce 2 p) (j := 1) (by decide) b
    (fun _ h => visible (mem_kept.mp h).1)
  have hit : collect 2 unit (chain n b) = some final := by
    unfold chain
    rw [collect_cons]
    change (step 2 p).bind (fun t => collect 2 t rest) = some final
    simpa only [step,fit,ite_true,Option.bind_some] using done
  exact ⟨eval final (fun _ => none),by simp [decideTables,hit]⟩

def signal : Nat → Bool
  | 0 => false
  | n+1 => !signal n

private theorem signal_next {j : Nat} (live : 0 < j) : signal (j+1-1) = !signal (j-1) := by
  have next : j+1-1 = (j-1)+1 := by omega
  rw [next]
  rfl

private theorem gate_next {j : Nat} {a : Assignment} {b : Bool} (switch : a 0 = some true)
    (head : a j = some b) : eval (gate j) a = true ↔ a (j+1) = some (!b) := by
  cases b <;> simp [eval,gate,switch,head,eq_comm]

private theorem forced_last {n j : Nat} {b : Bool} {a : Assignment} (pos : 0 < j)
    (switch : a 0 = some true) (head : a j = some (signal (j-1))) (all : Holds (chainFrom b n j) a) :
    b = signal (j+n-1) := by
  induction n generalizing j with
  | zero =>
    have terminal := all _ List.mem_cons_self
    simpa [eval,last,List.contains_iff_mem,head,eq_comm] using terminal
  | succ n ih =>
    have one := (gate_next switch head).mp (all _ List.mem_cons_self)
    have correct : a (j+1) = some (signal (j+1-1)) := (congrArg some (signal_next pos)).symm ▸ one
    have endBit := ih (j := j+1) (by omega) correct (fun t ht => all t (List.mem_cons_of_mem _ ht))
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endBit

private def stream (j : Nat) : Value := if j = 0 then some true else some (signal (j-1))

private theorem stream_satisfies {n j : Nat} (pos : 0 < j) (b : Bool) (fit : b = signal (j+n-1)) :
    Holds (chainFrom b n j) stream := by
  induction n generalizing j with
  | zero =>
    intro t ht
    have same : t = last j b := List.mem_singleton.mp ht
    rw [same]
    simp [eval,last,fit,stream,show j ≠ 0 by omega]
  | succ n ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | later
    · have start : stream j = some (signal (j-1)) := by simp [stream,show j ≠ 0 by omega]
      apply (gate_next (a := stream) (by simp [stream]) start).mpr
      simpa [stream] using congrArg some (signal_next pos)
    · exact ih (j := j+1) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using fit) t later

theorem chain_sat_iff (n : Nat) (b : Bool) : Sat (chain n b) ↔ b = signal n := by
  constructor
  · rintro ⟨a,all⟩
    have pins : a 0 = some true ∧ a 1 = some false := by
      have one := all first List.mem_cons_self
      simpa [eval,first] using one
    exact (forced_last (j := 1) (by decide) pins.1 pins.2
      (fun t ht => all t (List.mem_cons_of_mem _ ht))).trans (congrArg signal (by omega))
  · intro bOkay
    refine ⟨stream,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · decide +kernel
    · exact stream_satisfies (j := 1) (by decide) b (bOkay.trans (congrArg signal (by omega))) t tail

theorem chain_decides (n : Nat) (b : Bool) : decideTables 2 (chain n b) = some (b == signal n) := by
  obtain ⟨result,out⟩ := chain_finishes n b
  have eq := Bool.eq_iff_iff.mpr ((decideTables_exact out).trans ((chain_sat_iff n b).trans beq_iff_eq.symm))
  simpa only [eq] using out

def unary (v : Nat) : Table := ([v],[[none]])

theorem ordering_control :
    decideTables 1 [unary 0,unary 0,unary 1,unary 1] = some true ∧
      decideTables 1 [unary 0,unary 1,unary 0,unary 1] = none := by decide +kernel

open CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.TernaryExamples (k4Seed k4Pivot k4Boundary)

private def color (c : Choice) : Value := if c.2.1 % 3 = 0 then none else some (c.2.1 % 3 == 2)

private def different (x y : Nat) : Table :=
  ([x,y],palette.flatMap fun b => (palette.filter (· != b)).map fun c => [b,c])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem k4_factor_network_refuted :
    decideTables 3 [asTernary k4Boundary color (Ternary.table k4Seed k4Pivot k4Boundary),
      different 1 2,different 1 3,different 2 3] = some false := by decide +kernel

end Examples
end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables
