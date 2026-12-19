import ResidualColourPaletteBoundaryGateWitnessPureWide
import AutarkyWidth

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessParityScaffold

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open WitnessDefault (ChoiceRow)

set_option maxRecDepth 6500
set_option maxHeartbeats 1720000

abbrev Bits := Bool × Bool × Bool
abbrev Key := Nat × Bool

def source (n : Nat) : Nat := 2*n+2
def copy (n : Nat) : Nat := 2*n+3
def hub (b : Bool) : Nat := if b then 1 else 0
def patterns : List Bits :=
  [(false,true,true),(true,false,true),(true,true,false),(false,false,false)]

def gateRow (k : Key) (b : Bits) : ChoiceRow :=
  [(source k.1,b.1),(hub k.2,b.2.1),(copy k.1,b.2.2)]

def gate (k : Key) : CNF Nat := patterns.map (gateRow k)
def gates (n : Nat) : CNF Nat := gate (n,false) ++ gate (n,true)
def names (f : CNF Nat) : List Nat := f.distinctVars ++ [0,1]

def lifted (p : Literal Nat) : Literal Nat := (source p.1,p.2)
def renamed (f : CNF Nat) : CNF Nat := f.map (List.map lifted)
def expanded (f : CNF Nat) : CNF Nat := renamed f ++ (names f).flatMap gates

theorem gate_mem {f : CNF Nat} {k : Key} (used : k.1 ∈ names f) {r : ChoiceRow}
    (hr : r ∈ gate k) : r ∈ expanded f := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k.1,used,?_⟩
  obtain ⟨v,b⟩ := k
  cases b
  · exact List.mem_append_left _ hr
  · exact List.mem_append_right _ hr

theorem gate_row_vars (k : Key) (b : Bits) :
    (gateRow k b).map Prod.fst = [source k.1,hub k.2,copy k.1] := rfl

theorem row_names {f : CNF Nat} {r : ChoiceRow} (hr : r ∈ expanded f) :
    (∃ raw ∈ f,r = raw.map lifted) ∨ ∃ k : Key,k.1 ∈ names f ∧ r ∈ gate k := by
  rcases List.mem_append.mp hr with old | added
  · obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp old
    exact Or.inl ⟨raw,hraw,rfl⟩
  · obtain ⟨n,hn,here⟩ := List.mem_flatMap.mp added
    exact Or.inr ((List.mem_append.mp here).elim (fun h => ⟨(n,false),hn,h⟩) (fun h => ⟨(n,true),hn,h⟩))

private theorem occurs {f : CNF Nat} {r : ChoiceRow} (hr : r ∈ f) {p : Literal Nat} (hp : p ∈ r) :
    p.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,p.2,hp⟩

theorem used_names {f : CNF Nat} {v : Nat} (hv : v ∈ (expanded f).vars) :
    v = 0 ∨ v = 1 ∨ ∃ n ∈ names f,v = source n ∨ v = copy n := by
  obtain ⟨r,hr,b,hat⟩ := CNF.mem_vars.mp hv
  rcases row_names hr with ⟨raw,old,rfl⟩ | ⟨k,hk,inGate⟩
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp hat
    exact Or.inr (Or.inr ⟨p.1,List.mem_append_left _ (CNF.mem_distinctVars.mpr (occurs old hp)),
      Or.inl (congrArg Prod.fst eq).symm⟩)
  · obtain ⟨bits,_,rfl⟩ := List.mem_map.mp inGate
    simp only [gateRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hat
    rcases hat with h | h | h
    · exact Or.inr (Or.inr ⟨k.1,hk,Or.inl h.1⟩)
    · exact (show v = 0 ∨ v = 1 from by cases b : k.2 <;> simp [hub,b] at h ⊢ <;> tauto).elim
        Or.inl (fun hv => Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr ⟨k.1,hk,Or.inr h.1⟩)

theorem expanded_shape {f : CNF Nat} (proper : f.IsExactThreeDistinct) :
    (expanded f).IsExactThreeDistinct := by
  intro r hr
  rcases row_names hr with ⟨raw,old,rfl⟩ | ⟨k,_,inGate⟩
  · obtain ⟨size,nodup⟩ := proper raw old
    refine ⟨by simpa using size,?_⟩
    simpa only [List.map_map,Function.comp_def,lifted] using
      nodup.map (f := source) (fun a b eq => by simp only [source] at eq; omega)
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp inGate
    have sh : source k.1 ≠ hub k.2 := by cases k.2 <;> simp [source,hub]
    have sc : source k.1 ≠ copy k.1 := by simp [source,copy]
    have hc : hub k.2 ≠ copy k.1 := by cases k.2 <;> simp [copy,hub]
    exact ⟨rfl,by simp [gate_row_vars,sh,sc,hc]⟩

private theorem renamed_eval (f : CNF Nat) (a : Nat → Bool) :
    (renamed f).eval a = true ↔ f.eval (fun v => a (source v)) = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  have row_eq (r : ChoiceRow) :
      Clause.eval a (r.map lifted) = true ↔ r.eval (fun v => a (source v)) = true := by
    simp only [Clause.eval_eq_true_iff,List.mem_map]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,yes⟩
      exact ⟨p,hp,yes⟩
    · rintro ⟨p,hp,yes⟩
      exact ⟨lifted p,⟨p,hp,rfl⟩,yes⟩
  exact ⟨fun h r hr => (row_eq r).mp (h _ (List.mem_map_of_mem hr)),fun h r hr => by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (row_eq _).mpr (h _ hu)⟩

def extend (a : Nat → Bool) (v : Nat) : Bool :=
  if v < 2 then false else a ((v-2)/2)

theorem extend_source (a : Nat → Bool) (v : Nat) : extend a (source v) = a v := by
  simp [extend,source,show ¬ 2*v+2 < 2 by omega]

theorem extend_copy (a : Nat → Bool) (v : Nat) : extend a (copy v) = a v := by
  simp [extend,copy,show ¬ 2*v+3 < 2 by omega,show (2*v+1)/2 = v by omega]

private theorem extend_hub (a : Nat → Bool) (b : Bool) : extend a (hub b) = false := by
  cases b <;> rfl

theorem gate_extends (a : Nat → Bool) (k : Key) : (gate k).eval (extend a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> cases ha : a k.1 <;>
    simp [gateRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,extend_source,extend_copy,extend_hub,ha]

theorem expanded_exact (f : CNF Nat) : (expanded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(renamed_eval f a).mp ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_left _ hr))⟩
  · rintro ⟨a,model⟩
    refine ⟨extend a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases row_names hr with ⟨u,hu,rfl⟩ | ⟨k,_,inside⟩
    · have hit : (renamed f).eval (extend a) = true := (renamed_eval f _).mpr (by simpa [extend_source] using model)
      exact (CNF.eval_eq_true_iff ..).mp hit _ (List.mem_map_of_mem hu)
    · exact (CNF.eval_eq_true_iff ..).mp (gate_extends a k) _ inside

private def sees (x y z : Option Bool) (b : Bits) : Bool :=
  (x == some b.1) || (y == some b.2.1) || (z == some b.2.2)

private theorem local_total (x y z : Option Bool) :
    (x.isSome || y.isSome || z.isSome) = true → patterns.all (sees x y z) = true →
      (x.isSome && y.isSome && z.isSome) = true := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> decide +kernel

theorem gate_forces_autarky_support {f : CNF Nat} {a : Finset Nat} {w : Nat → Bool}
    (ok : Autarky f a w) {k : Key} (inside : gate k ⊆ f)
    (touch : source k.1 ∈ a ∨ hub k.2 ∈ a ∨ copy k.1 ∈ a) :
    source k.1 ∈ a ∧ hub k.2 ∈ a ∧ copy k.1 ∈ a := by
  let x := AutarkyWidth.restriction a w (source k.1)
  let y := AutarkyWidth.restriction a w (hub k.2)
  let z := AutarkyWidth.restriction a w (copy k.1)
  have mark (v : Nat) : (AutarkyWidth.restriction a w v).isSome = true ↔ v ∈ a := by
    by_cases h : v ∈ a <;> simp [AutarkyWidth.restriction,h]
  have fresh : (x.isSome || y.isSome || z.isSome) = true := by
    simpa only [x,y,z,Bool.or_eq_true,or_assoc,mark] using touch
  have all : patterns.all (sees x y z) = true := by
    apply List.all_eq_true.mpr
    intro bits hbits
    have present : gateRow k bits ∈ f := inside (List.mem_map_of_mem hbits)
    have touched : ∃ p ∈ gateRow k bits,p.1 ∈ a := by
      rcases touch with h | h | h
      · exact ⟨(source k.1,bits.1),by simp [gateRow],h⟩
      · exact ⟨(hub k.2,bits.2.1),by simp [gateRow],h⟩
      · exact ⟨(copy k.1,bits.2.2),by simp [gateRow],h⟩
    obtain ⟨p,hp,selected,sign⟩ := ok _ present touched
    simp only [gateRow,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp [sees,x,AutarkyWidth.restriction,selected,sign]
    · simp [sees,y,AutarkyWidth.restriction,selected,sign]
    · simp [sees,z,AutarkyWidth.restriction,selected,sign]
  simpa only [x,y,z,Bool.and_eq_true,and_assoc,mark] using local_total x y z fresh all

theorem autarky_assigns_all {f : CNF Nat} {a : Finset Nat} {w : Nat → Bool}
    (ok : Autarky (expanded f) a w) (touch : ∃ v ∈ (expanded f).vars,v ∈ a) :
    ∀ v ∈ (expanded f).vars,v ∈ a := by
  have reach (n : Nat) (b : Bool) (hn : n ∈ names f)
      (entered : source n ∈ a ∨ hub b ∈ a ∨ copy n ∈ a) :
      source n ∈ a ∧ hub b ∈ a ∧ copy n ∈ a :=
    gate_forces_autarky_support (k := (n,b)) ok (fun _ h => gate_mem (k := (n,b)) hn h) entered
  have seed : (0 : Nat) ∈ names f := by simp [names]
  obtain ⟨v,hv,assigned⟩ := touch
  have root : hub false ∈ a := by
    rcases used_names hv with rfl | rfl | ⟨n,hn,rfl | rfl⟩
    · exact assigned
    · have col := (reach 0 true seed (Or.inr (Or.inl assigned))).1
      exact (reach 0 false seed (Or.inl col)).2.1
    · exact (reach n false hn (Or.inl assigned)).2.1
    · exact (reach n false hn (Or.inr (Or.inr assigned))).2.1
  have anchor := (reach 0 true seed (Or.inl (reach 0 false seed (Or.inr (Or.inl root))).1)).2.1
  intro q hq
  rcases used_names hq with rfl | rfl | ⟨n,hn,rfl | rfl⟩
  · exact root
  · exact anchor
  · exact (reach n false hn (Or.inr (Or.inl root))).1
  · exact (reach n false hn (Or.inr (Or.inl root))).2.2

theorem no_proper_autarky {f : CNF Nat} {a : Finset Nat} {w : Nat → Bool}
    (scope : a ⊆ (expanded f).vars.toFinset) (full : a.Nonempty) (ok : Autarky (expanded f) a w) :
    a = (expanded f).vars.toFinset := by
  obtain ⟨v,hv⟩ := full
  exact Finset.Subset.antisymm scope (fun p hp =>
    autarky_assigns_all ok ⟨v,List.mem_toFinset.mp (scope hv),hv⟩ p (List.mem_toFinset.mp hp))

theorem touched_autarky_is_model {f : CNF Nat} {a : Finset Nat} {w : Nat → Bool}
    (ok : Autarky (expanded f) a w) (touch : ∃ v ∈ (expanded f).vars,v ∈ a)
    (proper : f.IsExactThreeDistinct) : (expanded f).eval w = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have nonempty : r ≠ [] := by
    have width := (expanded_shape proper r hr).1
    intro same
    rw [same] at width
    cases width
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil r nonempty
  obtain ⟨q,hq,_,yes⟩ := ok r hr ⟨p,hp,autarky_assigns_all ok touch _ (occurs hr hp)⟩
  exact (Clause.eval_eq_true_iff ..).mpr ⟨q,hq,yes⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessParityScaffold
