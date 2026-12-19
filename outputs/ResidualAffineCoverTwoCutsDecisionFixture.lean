import ResidualAffineCoverTwoCutsDecisionProduct

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Decision

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverTwoCuts (ask cell directions cut repeats ask_correct cut_exact)
open Product (Named BoardOn On pack fuse pack_mem pack_holds)

set_option maxRecDepth 16000
set_option maxHeartbeats 3900000

def owner (v : Nat) : Fin 3 := ⟨(v / 5) % 3,Nat.mod_lt _ (by decide)⟩
def pin (i : Fin 3) (v : Nat) (b : Bool) : Eqn := ⟨[5*i.val+v],b⟩
def gate (i : Fin 3) : Eqn := pin i 0 true
def switch (i : Fin 3) : Eqn := pin i 1 true
def output (i : Fin 3) (b : Bool) : Eqn := pin i 3 b

def part (i : Fin 3) : Query :=
  ([],[[gate i,switch i,pin i 2 false],
       [gate i,switch i,pin i 2 true],
       [gate i,pin i 1 false,output i false,pin i 4 false],
       [gate i,pin i 1 false,output i false,pin i 4 true],
       [gate i,pin i 1 false,output i true,pin i 4 false],
       [gate i,pin i 1 false,output i true,pin i 4 true]])

def root : Query := fuse part

def firstGuards (i : Fin 3) : Denials := [[switch i,gate i],[gate i,switch i]]
def upper : Denials := pack firstGuards
def selected : Denials := pack fun i => [[gate i,output i false],[gate i,output i true]]

def placed (i j : Fin 3) (e f : Eqn) (k : Fin 3) : Query :=
  ((if k = j then [f] else []) ++ (if k = i then [e] else []),(part k).2)

theorem part_located (i : Fin 3) : On owner i (part i) := by
  have test : ((part i).2.all fun d => d.all fun e => e.vars.all (fun v => owner v == i)) = true := by
    fin_cases i <;> decide +kernel
  refine ⟨fun e used => (List.not_mem_nil used).elim,?_⟩
  intro d hd e he v hv
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test d hd) e he) v hv)

theorem local_key_located {i : Fin 3} {e : Eqn} (known : e ∈ keys (part i)) : Named owner i e := by
  have test : ((keys (part i)).all fun e => e.vars.all (fun v => owner v == i)) = true := by
    fin_cases i <;> decide +kernel
  intro v hv
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp test e known) v hv)

private theorem direction_link {e : Eqn} (used : e ∈ directions root) : ∃ i, e ∈ directions (part i) := by
  have origin := List.mem_dedup.mp used
  rcases List.mem_append.mp origin with fromRaw | fromSums
  · obtain ⟨d,listed,found⟩ := List.mem_flatten.mp fromRaw
    obtain ⟨i,belongs⟩ := pack_mem.mp (show d ∈ pack (fun i => (part i).2) from listed)
    exact ⟨i,List.mem_dedup.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨d,belongs,found⟩))⟩
  · obtain ⟨d,listed,found⟩ := List.mem_flatMap.mp fromSums
    obtain ⟨i,belongs⟩ := pack_mem.mp (show d ∈ pack (fun i => (part i).2) from listed)
    exact ⟨i,List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,belongs,found⟩))⟩

theorem root_key_local {e : Eqn} (known : e ∈ keys root) : ∃ i,e ∈ keys (part i) := by
  obtain ⟨r,hr,variant⟩ := List.mem_flatMap.mp (List.mem_dedup.mp known)
  obtain ⟨i,where_⟩ := direction_link hr
  exact ⟨i,List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,where_,variant⟩)⟩

theorem local_to_root_key {i : Fin 3} {e : Eqn} (known : e ∈ keys (part i)) : e ∈ keys root := by
  obtain ⟨r,hr,variant⟩ := List.mem_flatMap.mp (List.mem_dedup.mp known)
  apply List.mem_dedup.mpr
  refine List.mem_flatMap.mpr ⟨r,List.mem_dedup.mpr ?_,variant⟩
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with fromRaw | fromSums
  · obtain ⟨d,belongs,found⟩ := List.mem_flatten.mp fromRaw
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨d,pack_mem.mpr ⟨i,belongs⟩,found⟩)
  · obtain ⟨d,belongs,found⟩ := List.mem_flatMap.mp fromSums
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,pack_mem.mpr ⟨i,belongs⟩,found⟩)

theorem location {i j : Fin 3} {e f : Eqn} (nearE : Named owner i e) (nearF : Named owner j f) (k : Fin 3) :
    On owner k (placed i j e f k) := by
  refine ⟨?_,(part_located k).2⟩
  intro r appears
  change r ∈ (if k=j then [f] else []) ++ (if k=i then [e] else []) at appears
  rcases List.mem_append.mp appears with hit | hit
  · by_cases same : k = j
    · subst k
      obtain rfl : r = f := by simpa using hit
      exact nearF
    · simp [same] at hit
  · by_cases same : k = i
    · subst k
      obtain rfl : r = e := by simpa using hit
      exact nearE
    · simp [same] at hit

theorem placement (i j : Fin 3) (e f : Eqn) (a : Assignment) :
    (cell root e f).1.Holds a ↔ (fuse (placed i j e f)).1.Holds a := by
  change AffineSystem.Holds [f,e] a ↔ AffineSystem.Holds (pack fun k => (placed i j e f k).1) a
  rw [pack_holds]
  constructor
  · intro on k r used
    apply on r
    change r ∈ (if k=j then [f] else []) ++ (if k=i then [e] else []) at used
    rcases List.mem_append.mp used with hf | he
    · by_cases same : k = j <;> simp_all
    · by_cases same : k = i <;> simp_all
  · intro on r used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact on j r (by simp [placed])
    · exact on i r (by simp [placed])

theorem local_gate_switch (i : Fin 3) :
    gate i ∈ keys (part i) ∧ switch i ∈ keys (part i) ∧
      output i false ∈ keys (part i) ∧ output i true ∈ keys (part i) := by
  fin_cases i <;> decide +kernel

theorem local_single_does_not_refute (i : Fin 3) :
    ((keys (part i)).all fun e =>
      !(XORSAT.solve (cut (part i) e).1) || (ask (cut (part i) e) != some false)) = true := by
  fin_cases i <;> decide +kernel

theorem each_denial_contains_gate {i : Fin 3} {d : Equations} (used : d ∈ (part i).2) : gate i ∈ d := by
  change d ∈ [[gate i,switch i,pin i 2 false],[gate i,switch i,pin i 2 true],
    [gate i,pin i 1 false,output i false,pin i 4 false],[gate i,pin i 1 false,output i false,pin i 4 true],
    [gate i,pin i 1 false,output i true,pin i 4 false],[gate i,pin i 1 false,output i true,pin i 4 true]] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.mem_cons_self

private def gateOff (i : Fin 3) (a : Assignment) : Assignment :=
  fun v => if v = 5*i.val then false else a v

private theorem gate_off_preserves {i : Fin 3} {a : Assignment} {e : Eqn}
    (used : e ∈ keys (part i)) (ordinary : e ≠ gate i) (on : e.Holds a) : e.Holds (gateOff i a) := by
  by_cases occurs : 5*i.val ∈ e.vars
  · have test : ((keys (part i)).all fun e => !(e.vars.contains (5*i.val)) || (e.vars == [5*i.val])) = true := by
      fin_cases i <;> decide +kernel
    have hit := List.all_eq_true.mp test e used
    rw [List.contains_iff_mem.mpr occurs] at hit
    have area : e.vars = [5*i.val] := beq_iff_eq.mp hit
    have rhs : e.rhs = false := Bool.eq_false_of_not_eq_true (fun bad => ordinary (by
      cases e
      simp_all [gate,pin]))
    simp only [AffineEquation.Holds,area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,rhs]
    simp [gateOff]
  · have same : e.vars.map (gateOff i a) = e.vars.map a := List.map_congr_left fun v hv => by
      have apart : v ≠ 5*i.val := fun h => occurs (h ▸ hv)
      simp [gateOff,apart]
    simpa only [AffineEquation.Holds,same] using on

private theorem no_gate_refutation {i : Fin 3} {e f : Eqn}
    (he : e ∈ keys (part i)) (hf : f ∈ keys (part i)) (eNe : e ≠ gate i) (fNe : f ≠ gate i)
    (alive : XORSAT.Satisfiable (cell (part i) e f).1) : ask (cell (part i) e f) ≠ some false := by
  intro wrong
  obtain ⟨a,on⟩ := alive
  have eOn : e.Holds a := on e (by simp [cell,cut,part])
  have fOn : f.Holds a := on f (by simp [cell,cut,part])
  have orig : AffineCoverClosure.Holds (part i) (gateOff i a) := by
    refine ⟨fun _ used => (List.not_mem_nil used).elim,fun d hd hits => ?_⟩
    have gateYes := hits (gate i) (each_denial_contains_gate hd)
    simp [gate,pin,gateOff,AffineEquation.Holds] at gateYes
  have result := (cut_exact (cut (part i) e) f (gateOff i a)).mpr
    ⟨gate_off_preserves hf fNe fOn,(cut_exact (part i) e (gateOff i a)).mpr ⟨gate_off_preserves he eNe eOn,orig⟩⟩
  exact (by decide : false ≠ true) ((ask_correct _ false wrong).mpr ⟨gateOff i a,result⟩)

private theorem refuted_with_gate {i : Fin 3} {e : Eqn} (used : e ∈ keys (part i))
    (live : XORSAT.Satisfiable (cell (part i) (gate i) e).1)
    (hit : ask (cell (part i) (gate i) e) = some false) : e = switch i := by
  have check : ((keys (part i)).all fun e => (e == switch i) ||
      !(XORSAT.solve (cell (part i) (gate i) e).1) ||
      (ask (cell (part i) (gate i) e) != some false)) = true := by
    fin_cases i <;> decide +kernel
  have fact := List.all_eq_true.mp check e used
  rw [hit,(XORSAT.solve_eq_true_iff _).mpr live] at fact
  simpa using fact

theorem local_learning_limit (i : Fin 3) : learn (part i) ⊆ firstGuards i := by
  intro d hd
  obtain ⟨e,he,f,hf,proof,rfl⟩ := learned_exact.mp hd
  by_cases isE : e = gate i
  · subst e
    obtain rfl := refuted_with_gate hf proof.1 proof.2.2
    simp [firstGuards]
  by_cases isF : f = gate i
  · subst f
    have flipped : ask (cell (part i) (gate i) e) = some false :=
      ask_refutation_monotone (large := cell (part i) e (gate i)) (small := cell (part i) (gate i) e)
        (fun a board r used => by
          change r ∈ [gate i,e] at used
          simp only [List.mem_cons,List.not_mem_nil,or_false] at used
          rcases used with atGate | atElse
          · subst r
            exact board (gate i) (by simp [cell,cut,part])
          · subst r
            exact board e (by simp [cell,cut,part])) (fun _ h => h) proof.2.2
    have opposite : XORSAT.Satisfiable (cell (part i) (gate i) e).1 := by
      obtain ⟨a,on⟩ := proof.1
      refine ⟨a,?_⟩
      simpa [cell,cut,part,AffineSystem.Holds,and_comm] using on
    obtain rfl := refuted_with_gate he opposite flipped
    simp [firstGuards]
  exact (no_gate_refutation he hf isE isF proof.1 proof.2.2).elim

theorem part_untouched (i : Fin 3) : AffineCoverClosure.close (part i) = part i := by
  have idle : AffineCoverClosure.advance (part i) = part i := by fin_cases i <;> decide +kernel
  exact Function.iterate_fixed idle _

theorem root_fixed : AffineCoverGrouped.Saturation.close root = root := by
  have idle : AffineCoverGrouped.Saturation.step root = root := by decide +kernel
  exact Function.iterate_fixed idle _

theorem upper_fixed : AffineCoverGrouped.Saturation.step ([],root.2 ++ upper) = ([],root.2 ++ upper) := by
  decide +kernel

theorem selected_suffices :
    AffineCoverGrouped.Saturation.run ([],root.2 ++ selected) = some true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Decision

