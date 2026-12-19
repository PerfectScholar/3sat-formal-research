import ResidualNAEQuadraticParityCoreSignedClique

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def scope (ps : List Pin) : List Nat :=
  (ps.flatMap (fun p=>[p.1.1,p.1.2])).dedup

def options (ps : List Pin) : Vertices :=
  (scope ps).flatMap (fun v=>[(v,true),(v,false)])

def grow (ps : List Pin) (ls : Vertices) (l : Vertex) : Vertices :=
  if (ls.map Prod.fst).contains l.1 then ls
  else if ls.all (fun q=>ps.contains (signedPin l q)) then l::ls else ls

def greedy (ps : List Pin) (root : Nat) : Vertices :=
  (options ps).foldl (grow ps) [(root,true)]

def ready (ps : List Pin) (ls : Vertices) : Bool :=
  decide (4≤ls.length) && (cliquePins ls).dedup==cliquePins ls &&
    (cliquePins ls).all (fun p=>ps.contains p)

def choose (ps : List Pin) : Option Vertices :=
  ((scope ps).map (greedy ps)).find? (ready ps)

theorem choose_data {ps : List Pin} {ls : Vertices} (h : choose ps=some ls) :
    4≤ls.length ∧ (cliquePins ls).Nodup ∧ cliquePins ls⊆ps := by
  have yes := List.find?_some (show ((scope ps).map (greedy ps)).find? (ready ps)=some ls from h)
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.contains_iff_mem] at yes
  exact ⟨yes.1.1,yes.1.2 ▸ List.nodup_dedup _,yes.2⟩

theorem floor_pos {n : Nat} (h : 4≤n) : 0<cliqueFloor n := by
  have square : 3^2≤(n-1)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold cliqueFloor
  omega

theorem clique_inconsistent {ls : Vertices} (h : 4≤ls.length) :
    XORSAT.solve (equations (cliquePins ls))=false := by
  cases result : XORSAT.solve (equations (cliquePins ls)) with
  | false => rfl
  | true =>
    obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp result
    have zero : Trace.badCount (badPin a) (cliquePins ls)=0 := by
      unfold Trace.badCount
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro p hp
      simp [badPin,(pins_hold _ _).mp fit p hp]
    have lower := clique_lower a ls (by omega)
    rw [zero] at lower
    exact (Nat.not_lt_of_ge lower (floor_pos h)).elim

theorem selected_count_le (bad : Pin→Bool) {cs : Capacities} {ps : List Pin}
    (nd : ps.Nodup) (sub : ps⊆cs.map Prod.fst) :
    Trace.badCount bad ps≤(cs.filter (fun r=>ps.contains r.1 && bad r.1)).length := by
  have included : ps.filter bad ⊆ (cs.filter (fun r=>ps.contains r.1 && bad r.1)).map Prod.fst := by
    intro p hp
    obtain ⟨inside,hit⟩ := List.mem_filter.mp hp
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp (sub inside)
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨rm,by simp [eq,inside,hit]⟩,eq⟩
  simpa [Trace.badCount] using (nd.filter bad).length_le_of_subset included

theorem charge_sound (a : Nat→Bool) {cs : Capacities} {ls : Vertices}
    (h : 4≤ls.length) (nd : (cliquePins ls).Nodup) (sub : cliquePins ls⊆cs.map Prod.fst) :
    pay cs (cliquePins ls)*cliqueFloor ls.length+
      cost (badPin a) (reduce cs (cliquePins ls) (pay cs (cliquePins ls)))≤cost (badPin a) cs := by
  have split := pay_identity (badPin a) sub (clique_inconsistent h)
  have count := (clique_lower a ls (by omega)).trans (selected_count_le (badPin a) nd sub)
  have scaled := Nat.mul_le_mul_left (pay cs (cliquePins ls)) count
  omega

theorem charge_total {cs : Capacities} {ls : Vertices}
    (h : 4≤ls.length) (nd : (cliquePins ls).Nodup) (sub : cliquePins ls⊆cs.map Prod.fst) :
    pay cs (cliquePins ls)*cliqueFloor ls.length+
      ((reduce cs (cliquePins ls) (pay cs (cliquePins ls))).map Prod.snd).sum≤(cs.map Prod.snd).sum := by
  have split := pay_identity (fun _=>true) sub (clique_inconsistent h)
  have all : cliqueFloor ls.length≤Trace.badCount (fun _=>true) (cliquePins ls) := by
    have b := (clique_lower (fun _=>false) ls (by omega)).trans (List.length_filter_le _ _)
    simpa [Trace.badCount] using b
  have count := all.trans (selected_count_le (fun _=>true) nd sub)
  have scaled := Nat.mul_le_mul_left (pay cs (cliquePins ls)) count
  change (cs.map Prod.snd).sum = ((reduce cs (cliquePins ls) (pay cs (cliquePins ls))).map Prod.snd).sum + pay cs (cliquePins ls) * (cs.filter (fun r=> (cliquePins ls).contains r.1 && true)).length at split
  omega

def tick (s : Account) : Account :=
  match choose (s.2.map Prod.fst) with
  | none => ParityCore.tick s
  | some ls => let ps:=cliquePins ls; let fee:=pay s.2 ps
               (s.1+fee*cliqueFloor ls.length,reduce s.2 ps fee)

def assess (cs : Capacities) : Account := tick^[cs.length] (0,cs)

theorem tick_bound (a : Nat→Bool) (s : Account) :
    (tick s).1+cost (badPin a) (tick s).2 ≤ s.1+cost (badPin a) s.2 := by
  cases h : choose (s.2.map Prod.fst) with
  | none => simpa [tick,h] using ParityCore.tick_bound a s
  | some ls =>
    obtain ⟨width,nd,sub⟩ := choose_data h
    have charge := charge_sound a width nd sub
    simp only [tick,h]
    omega

theorem tick_total (s : Account) :
    (tick s).1+((tick s).2.map Prod.snd).sum ≤ s.1+(s.2.map Prod.snd).sum := by
  cases h : choose (s.2.map Prod.fst) with
  | none => simpa [tick,h] using ParityCore.tick_total s
  | some ls =>
    obtain ⟨width,nd,sub⟩ := choose_data h
    have charge := charge_total width nd sub
    simp only [tick,h]
    omega

theorem tick_pins_subset (s : Account) : (tick s).2.map Prod.fst⊆s.2.map Prod.fst := by
  cases h : choose (s.2.map Prod.fst) with
  | none => simpa [tick,h] using ParityCore.tick_pins_subset s
  | some ls =>
    intro p hp
    simp only [tick,h] at hp
    obtain ⟨r,hr,found⟩ := List.mem_map.mp hp
    obtain ⟨before,old,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    exact List.mem_map.mpr ⟨before,old,found⟩

theorem tick_valid {s : Account} (v : valid s.2) : valid (tick s).2 := by
  cases h : choose (s.2.map Prod.fst) with
  | none => simpa [tick,h] using ParityCore.tick_valid v
  | some ls =>
    intro r hr
    simp only [tick,h] at hr
    exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hr).2)

theorem tick_stay {s : Account} (h : XORSAT.solve (equations (s.2.map Prod.fst))=true) :
    tick s=s := by
  cases find : choose (s.2.map Prod.fst) with
  | none => simp [tick,find,ParityCore.tick,h]
  | some ls =>
    obtain ⟨width,_,sub⟩ := choose_data find
    obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp h
    have sat := (XORSAT.solve_eq_true_iff (equations (cliquePins ls))).mpr
      ⟨a,(pins_hold _ _).mpr (fun p hp=>(pins_hold _ _).mp fit p (sub hp))⟩
    rw [clique_inconsistent width] at sat
    contradiction

theorem tick_short {s : Account} (v : valid s.2)
    (h : XORSAT.solve (equations (s.2.map Prod.fst))=false) :
    (tick s).2.length<s.2.length := by
  cases find : choose (s.2.map Prod.fst) with
  | none =>
    simpa [tick,find,ParityCore.tick,h] using
      (pay_decreases_rows v (core_subset (s.2.map Prod.fst)) (core_inconsistent h)).2
  | some ls =>
    obtain ⟨width,_,sub⟩ := choose_data find
    simpa [tick,find] using (pay_decreases_rows v sub (clique_inconsistent width)).2

theorem assess_bound (a : Nat→Bool) (cs : Capacities) :
    (assess cs).1+cost (badPin a) (assess cs).2≤cost (badPin a) cs := by
  have inv (n : Nat) : (tick^[n] (0,cs)).1+cost (badPin a) (tick^[n] (0,cs)).2≤cost (badPin a) cs := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_bound a _).trans ih
  exact inv cs.length

theorem assess_pins_subset (cs : Capacities) :
    (assess cs).2.map Prod.fst⊆cs.map Prod.fst := by
  have inv (n : Nat) : (tick^[n] (0,cs)).2.map Prod.fst⊆cs.map Prod.fst := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ hp => ih (tick_pins_subset _ hp)
  exact inv cs.length

theorem assess_consistent {cs : Capacities} (v : valid cs) :
    XORSAT.solve (equations ((assess cs).2.map Prod.fst))=true := by
  have stop (s : Account) (n : Nat) (fit : valid s.2) (enough : s.2.length≤n) :
      XORSAT.solve (equations (((tick^[n] s).2).map Prod.fst))=true := by
    induction n generalizing s with
    | zero =>
      have empty : s.2=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      have yes : XORSAT.solve (equations [])=true := by decide +kernel
      simpa only [Function.iterate_zero_apply,empty,List.map_nil] using yes
    | succ n ih =>
      cases h : XORSAT.solve (equations (s.2.map Prod.fst)) with
      | true => rwa [Function.iterate_fixed (tick_stay h)]
      | false =>
        have short := tick_short fit h
        rw [Function.iterate_succ_apply]
        exact ih _ (tick_valid fit) (by omega)
  exact stop (0,cs) cs.length v le_rfl

#print axioms choose_data
#print axioms clique_inconsistent
#print axioms assess_bound
#print axioms assess_pins_subset
#print axioms assess_consistent

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique



