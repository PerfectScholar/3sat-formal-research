import ResidualAffineBatchRepairNative
import ResidualAffineRelativeBasisNative

/-! Join ordinary regions by the affine span of their contributions to the shared equations. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear_add)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_agree)

local notation "value" => GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear

abbrev Support := List Nat

def localCore (g : Equations) (ns : Support) : Equations :=
  g.filter fun e => e.vars.all ns.contains

def fragment (ns : Support) (e : Eqn) : Eqn := ⟨e.vars.filter ns.contains,false⟩

def interfaceFor (g : Equations) (ns : Support) (background : Equations) : Equations :=
  AffineRelativeBasis.select (directions background) (g.map (fragment ns))

def interface (g : Equations) (ns : Support) : Equations :=
  interfaceFor g ns (localCore g ns)

def patch (ns : Support) (a b : Nat → Bool) (v : Nat) : Bool :=
  if ns.contains v then b v else a v

def localSolve (s : State) : Option Bool :=
  (AffineRelativeBasis.solveRank 2 s).orElse fun _ => BatchRepair.attempt s

def impossible : Eqn := ⟨[],true⟩

def atBit (e : Eqn) (b : Bool) : Eqn := ⟨e.vars,b⟩

def admit (e : Eqn) (b₀ b₁ : Bool) : Equations :=
  if b₀ then (if b₁ then [] else [atBit e false]) else
    (if b₁ then [atBit e true] else [impossible])

def checks (s : State) (basis : Equations) : Option Equations :=
  match basis with
  | [] => (localSolve s).map fun b => if b then [] else [impossible]
  | [e] => (localSolve (atBit e false :: s.1,s.2)).bind fun left =>
      (localSolve (atBit e true :: s.1,s.2)).map (admit e left)
  | _ :: _ :: _ => none

def packet (s : State) (ns : Support) : Option Equations :=
  checks (localCore s.1 ns,localRows s.2 ns) (interface s.1 ns)

theorem local_core_preserves {g : Equations} {ns : Support} {a : Nat → Bool} (model : g.Holds a) :
    (localCore g ns).Holds a :=
  fun r hr => model r (List.mem_filter.mp hr).1

theorem interface_for_scope {g background : Equations} {ns : Support} {e : Eqn}
    (used : e ∈ interfaceFor g ns background) : e.rhs = false ∧ e.vars ⊆ ns := by
  have listed := (AffineRelativeBasis.select_sublist (directions background) (g.map (fragment ns))).subset used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp listed)
  exact ⟨rfl,fun v hv => List.contains_iff_mem.mp (List.mem_filter.mp hv).2⟩

theorem interface_scope {g : Equations} {ns : Support} {e : Eqn} (used : e ∈ interface g ns) :
    e.rhs = false ∧ e.vars ⊆ ns :=
  interface_for_scope used

theorem interface_complete {g : Equations} {ns : Support} {t : Nat → Bool}
    (hom : (directions (localCore g ns)).Holds t) (agrees : (interface g ns).Holds t) :
    ∀ e ∈ g, value (e.vars.filter ns.contains) t = false := by
  have all := (AffineRelativeBasis.select_exact _ _ t hom).mp agrees
  exact fun e used => all (fragment ns e) (List.mem_map_of_mem used)

theorem interface_for_cap_iff (g : Equations) (ns : Support) (background : Equations) (k : Nat) :
    (interfaceFor g ns background).length ≤ k ↔ ∃ basis : Equations, basis.length ≤ k ∧
      AffineRelativeBasis.Presents (directions background) (g.map (fragment ns)) basis := by
  have zeroRow : XORSAT.Satisfiable (g.map (fragment ns) ++ directions background) := by
    have zero (vs : List Nat) : value vs (fun _ => false) = false := by
      simp [GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear,List.map_const',List.sum_replicate,
        ← Bool.zero_eq_false]
    refine ⟨fun _ => false,?_⟩
    apply (AffineRelativeBasis.holds_append ..).mpr
    constructor
    · intro e used
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
      exact zero _
    · intro e used
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
      exact zero _
  exact AffineRelativeBasis.select_cap_iff _ _ _ zeroRow

theorem interface_cap_iff (g : Equations) (ns : Support) (k : Nat) :
    (interface g ns).length ≤ k ↔ ∃ basis : Equations, basis.length ≤ k ∧
      AffineRelativeBasis.Presents (directions (localCore g ns)) (g.map (fragment ns)) basis :=
  interface_for_cap_iff g ns (localCore g ns) k

private theorem affine_change (ns : Support) (a b : Nat → Bool) (vs : List Nat) :
    value vs (patch ns a b) =
      value vs a + value (vs.filter ns.contains) (fun v => b v + a v) := by
  have cons (v : Nat) (rest : List Nat) (x : Nat → Bool) :
      value (v::rest) x = x v + value rest x := rfl
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    rw [cons,cons,ih,List.filter_cons]
    by_cases seen : ns.contains v = true
    · rw [ite_eq_left seen,cons]
      have eq : patch ns a b v = b v := ite_eq_left seen
      rw [eq]
      generalize a v = x
      generalize b v = y
      generalize value rest a = z
      generalize value (List.filter (List.contains ns) rest) (fun v => b v + a v) = w
      cases x <;> cases y <;> cases z <;> cases w <;> decide
    · rw [ite_eq_right seen]
      have eq : patch ns a b v = a v := ite_eq_right seen
      rw [eq,add_assoc]

theorem patch_iff_fragments {g : Equations} {ns : Support} {a b : Nat → Bool}
    (base : g.Holds a) : g.Holds (patch ns a b) ↔
      ∀ e ∈ g, value (e.vars.filter ns.contains) (fun v => b v + a v) = false := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro used
  change value e.vars (patch ns a b) = e.rhs ↔ _
  rw [affine_change,show value e.vars a = e.rhs from base e used]
  generalize value (e.vars.filter ns.contains) (fun v => b v + a v) = delta
  cases e.rhs <;> cases delta <;> decide

theorem patch_affine {g : Equations} {ns : Support} {a b : Nat → Bool}
    (base : g.Holds a) (local_ : (localCore g ns).Holds b)
    (charge : ∀ e ∈ interface g ns, value e.vars a = value e.vars b) :
    g.Holds (patch ns a b) := by
  let t (v : Nat) := b v + a v
  have hom : (directions (localCore g ns)).Holds t :=
    (translated (localCore g ns) a b (local_core_preserves base)).mp local_
  have same : (interface g ns).Holds t := by
    intro e he
    change value e.vars (fun v => b v+a v) = e.rhs
    rw [linear_add,charge e he,(interface_scope he).1]
    generalize value e.vars b = x
    cases x <;> decide
  intro e he
  change value e.vars (patch ns a b) = e.rhs
  have rhs : value e.vars a = e.rhs := base e he
  rw [affine_change,interface_complete hom same e he,rhs]
  cases e.rhs <;> decide

theorem local_solve_exact {s : State} {b : Bool} (hit : localSolve s = some b) :
    b = true ↔ Satisfiable s := by
  cases ranked : AffineRelativeBasis.solveRank 2 s with
  | none => exact BatchRepair.attempt_exact (by simpa [localSolve,ranked] using hit)
  | some v =>
    exact AffineRelativeBasis.solveRank_exact (by simpa [localSolve,ranked] using hit : AffineRelativeBasis.solveRank 2 s = some b)

private theorem constant_exact (a : Nat → Bool) (flag : Bool) :
    AffineSystem.Holds (if flag then [] else [impossible]) a ↔ flag = true := by
  cases flag <;> simp [impossible,AffineSystem.Holds,AffineEquation.Holds,← Bool.zero_eq_false]

private theorem admit_exact (e : Eqn) (b₀ b₁ : Bool) (a : Nat → Bool) :
    (admit e b₀ b₁).Holds a ↔ (if value e.vars a then b₁ else b₀) = true := by
  cases b₀ <;> cases b₁ <;> cases h : value e.vars a <;>
    simp [admit,impossible,atBit,AffineSystem.Holds,AffineEquation.Holds,
      show (e.vars.map a).sum = value e.vars a from rfl,h,← Bool.zero_eq_false]

theorem checks_exact {s : State} {basis summary : Equations} (hit : checks s basis = some summary)
    (a : Nat → Bool) :
    summary.Holds a ↔ ∃ b, s.1.Holds b ∧ s.2.eval b = true ∧
      ∀ e ∈ basis, value e.vars a = value e.vars b := by
  rcases basis with _ | ⟨e,_ | ⟨d,rest⟩⟩
  · obtain ⟨flag,checked,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [constant_exact,local_solve_exact checked]
    simp [Satisfiable]
  · obtain ⟨zero,check₀,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨one,check₁,rfl⟩ := Option.map_eq_some_iff.mp tail
    rw [admit_exact]
    have side (bit : Bool) : (∃ b, (AffineSystem.Holds (atBit e bit :: s.1) b) ∧ s.2.eval b = true) ↔
        ∃ b, s.1.Holds b ∧ s.2.eval b = true ∧ bit = value e.vars b := by
      simp only [AffineSystem.Holds,List.forall_mem_cons,atBit,AffineEquation.Holds]
      change (∃ b, (value e.vars b = bit ∧ s.1.Holds b) ∧ s.2.eval b = true) ↔ _
      constructor
      · rintro ⟨b,⟨h,k⟩,ordinary⟩; exact ⟨b,k,ordinary,h.symm⟩
      · rintro ⟨b,k,ordinary,h⟩; exact ⟨b,⟨h.symm,k⟩,ordinary⟩
    cases eq : value e.vars a
    · simpa [Satisfiable,eq] using (local_solve_exact check₀).trans (side false)
    · simpa [Satisfiable,eq] using (local_solve_exact check₁).trans (side true)
  · contradiction

theorem checks_scope {s : State} {ns : Support} {basis summary : Equations}
    (hit : checks s basis = some summary) (within : ∀ e ∈ basis, e.vars ⊆ ns) :
    ∀ e ∈ summary, e.vars ⊆ ns := by
  rcases basis with _ | ⟨e,_ | ⟨d,rest⟩⟩
  · obtain ⟨flag,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases flag <;> simp [impossible]
  · obtain ⟨l,_,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp more
    have confined := within e List.mem_cons_self
    cases l <;> cases r <;> simp [admit,impossible,atBit,confined]
  · contradiction

theorem packet_scope {s : State} {ns : Support} {summary : Equations}
    (hit : packet s ns = some summary) :
    ∀ e ∈ summary, e.vars ⊆ ns :=
  checks_scope hit (fun _ he => (interface_scope he).2)

theorem packet_repair {s : State} {ns : Support} {summary : Equations}
    (hit : packet s ns = some summary) (closed : ∀ r ∈ localRows s.2 ns, ∀ l ∈ r, l.1 ∈ ns)
    {a : Nat → Bool} (base : s.1.Holds a) (allowed : summary.Holds a) :
    ∃ b, s.1.Holds b ∧ (localRows s.2 ns).eval b = true ∧ ∀ v ∉ ns, b v = a v := by
  obtain ⟨b,local_,ordinary,same⟩ := (checks_exact hit a).mp allowed
  have valid := patch_affine base local_ same
  refine ⟨patch ns a b,valid,?_,fun v hv => ite_eq_right (fun h => hv (List.contains_iff_mem.mp h))⟩
  exact (CNF.eval_congr (fun v hv => by
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp hv
    exact ite_eq_left (List.contains_iff_mem.mpr (closed r hr (v,s) hl)))).trans ordinary

theorem packet_accepts {s : State} {ns : Support} {summary : Equations}
    (hit : packet s ns = some summary) {a : Nat → Bool} (base : s.1.Holds a)
    (good : (localRows s.2 ns).eval a = true) : summary.Holds a :=
  (checks_exact hit a).mpr ⟨a,local_core_preserves base,good,fun _ _ => rfl⟩

def reports (s : State) : List (Option Equations) := (regions s.2).map (packet s)

def assemble (g : Equations) (reply : List (Option Equations)) : Equations :=
  g ++ (reply.filterMap id).flatten

def finish (g : Equations) (reply : List (Option Equations)) : Option Equations :=
  if reply.all Option.isSome then some (assemble g reply) else none

def compile (s : State) : Option Equations :=
  if s.2.contains [] then some [impossible] else finish s.1 (reports s)

def attempt (s : State) : Option Bool := (compile (BatchRepair.expose s)).map XORSAT.solve

structure PacketLaw (s : State) (ns : Support) (summary : Equations) : Prop where
  within : ∀ e ∈ summary, e.vars ⊆ ns
  repair {a : Nat → Bool} : s.1.Holds a → summary.Holds a →
    ∃ b, s.1.Holds b ∧ (localRows s.2 ns).eval b = true ∧ ∀ v ∉ ns, b v = a v
  accepts {a : Nat → Bool} : s.1.Holds a → (localRows s.2 ns).eval a = true → summary.Holds a

def PacketsExact (s : State) (offer : Support → Option Equations) : Prop :=
  ∀ ns ∈ regions s.2, ∀ summary, offer ns = some summary → PacketLaw s ns summary

private theorem local_packet_law (s : State) : PacketsExact s (packet s) := by
  intro ns active summary hit
  refine ⟨packet_scope hit,packet_repair hit ?_,packet_accepts hit⟩
  intro r hr l hl
  exact CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.region_closed active hr hl

def ValidPacketsFor (s : State) (offer : Support → Option Equations) (a : Nat → Bool) : Prop :=
  ∀ ns ∈ regions s.2, ∀ summary, offer ns = some summary → summary.Holds a

def ValidPackets (s : State) (a : Nat → Bool) : Prop := ValidPacketsFor s (packet s) a

private theorem assemble_exact_for (s : State) (offer : Support → Option Equations) (a : Nat → Bool) :
    (assemble s.1 ((regions s.2).map offer)).Holds a ↔ s.1.Holds a ∧ ValidPacketsFor s offer a := by
  rw [assemble,AffineRelativeBasis.holds_append]
  apply and_congr_right
  intro _
  constructor
  · intro tail ns hn summary hit e he
    have exists_ : some summary ∈ (regions s.2).map offer :=
      hit ▸ List.mem_map_of_mem (f := offer) hn
    have kept : summary ∈ ((regions s.2).map offer).filterMap id :=
      List.mem_filterMap.mpr ⟨some summary,exists_,rfl⟩
    exact tail e (List.mem_flatten.mpr ⟨summary,kept,he⟩)
  · intro valid e he
    obtain ⟨summary,inReports,here⟩ := List.mem_flatten.mp he
    obtain ⟨old,listed,eq⟩ := List.mem_filterMap.mp inReports
    obtain ⟨ns,hns,rfl⟩ := List.mem_map.mp listed
    exact valid ns hns summary eq e here

theorem assemble_exact (s : State) (a : Nat → Bool) :
    (assemble s.1 (reports s)).Holds a ↔ s.1.Holds a ∧ ValidPackets s a :=
  assemble_exact_for s (packet s) a

private theorem regions_disjoint {f : CNF Nat} {ns ms : Support}
    (hn : ns ∈ regions f) (hm : ms ∈ regions f) (different : ms ≠ ns) :
    ∀ v ∈ ms,v ∉ ns :=
  fun _ x y => different (region_agree hm hn x y)

private theorem restore_regions_for (s : State) {offer : Support → Option Equations}
    (sound : PacketsExact s offer) (ready : ((regions s.2).map offer).all Option.isSome = true)
    (a : Nat → Bool) (base : s.1.Holds a) (initial : ValidPacketsFor s offer a) :
    ∃ b, s.1.Holds b ∧ ∀ ns ∈ regions s.2,(localRows s.2 ns).eval b = true := by
  have fill (todo : List Support) (sub : todo ⊆ regions s.2) :
      ∃ b, s.1.Holds b ∧ ValidPacketsFor s offer b ∧ ∀ ns ∈ todo,(localRows s.2 ns).eval b = true := by
    induction todo with
    | nil => exact ⟨a,base,initial,fun _ h => (List.not_mem_nil h).elim⟩
    | cons ns rest ih =>
      have active : ns ∈ regions s.2 := sub List.mem_cons_self
      obtain ⟨old,valid,fits,done⟩ := ih (fun w hw => sub (List.mem_cons_of_mem _ hw))
      have reported : offer ns ∈ (regions s.2).map offer := List.mem_map_of_mem active
      obtain ⟨summary,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ready _ reported)
      obtain ⟨b,good,new,agrees⟩ := (sound ns active summary hit).repair valid (fits ns active summary hit)
      have outside {ms : Support} (inAll : ms ∈ regions s.2) (apart : ms ≠ ns) :
          ∀ v ∈ ms,b v = old v := fun v hv => agrees v (regions_disjoint active inAll apart v hv)
      refine ⟨b,good,?_,?_⟩
      · intro ms hm board got
        by_cases same : ms = ns
        · subst ms
          exact (sound ns hm board got).accepts good new
        · intro e he
          have keeps : e.vars.map b = e.vars.map old := List.map_congr_left
            (fun v hv => outside hm same v ((sound ms hm board got).within e he hv))
          simpa only [AffineEquation.Holds,keeps] using fits ms hm board got e he
      · intro ms hm
        have all : ms ∈ regions s.2 := sub hm
        by_cases same : ms = ns
        · simpa only [same] using new
        · have earlier : ms ∈ rest := (List.mem_cons.mp hm).resolve_left same
          have preserve : (localRows s.2 ms).eval b = (localRows s.2 ms).eval old := by
            apply CNF.eval_congr
            intro v hv
            obtain ⟨r,hr,pol,hl⟩ := CNF.mem_vars.mp hv
            have reads := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.region_closed all hr hl
            exact outside all same v reads
          exact preserve.trans (done ms earlier)
  obtain ⟨b,good,_,covered⟩ := fill (regions s.2) (fun _ h => h)
  exact ⟨b,good,covered⟩

theorem restore_regions (s : State) (ready : (reports s).all Option.isSome = true) (a : Nat → Bool)
    (base : s.1.Holds a) (initial : ValidPackets s a) :
    ∃ b, s.1.Holds b ∧ ∀ ns ∈ regions s.2,(localRows s.2 ns).eval b = true :=
  restore_regions_for s (local_packet_law s) ready a base initial

private theorem assemble_sat_for {s : State} {offer : Support → Option Equations} (sound : PacketsExact s offer)
    (noEmpty : ([] : Clause Nat) ∉ s.2) (ready : ((regions s.2).map offer).all Option.isSome = true) :
    XORSAT.Satisfiable (assemble s.1 ((regions s.2).map offer)) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,combined⟩
    have ⟨base,initial⟩ := (assemble_exact_for s offer a).mp combined
    obtain ⟨b,valid,done⟩ := restore_regions_for s sound ready a base initial
    refine ⟨b,valid,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r present
    have nonempty : r ≠ [] := fun h => noEmpty (h ▸ present)
    obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil r nonempty
    obtain ⟨ns,hn,there⟩ := region_cover (CNF.mem_vars.mpr ⟨r,present,l.2,seen⟩)
    exact (CNF.eval_eq_true_iff ..).mp (done ns hn) r (mem_local.mpr ⟨present,l,seen,there⟩)
  · rintro ⟨a,base,cnf⟩
    refine ⟨a,(assemble_exact_for s offer a).mpr ⟨base,?_⟩⟩
    intro ns active summary hit
    exact (sound ns active summary hit).accepts base ((CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp cnf r (mem_local.mp hr).1))

theorem assemble_sat {s : State} (noEmpty : ([] : Clause Nat) ∉ s.2)
    (ready : (reports s).all Option.isSome = true) :
    XORSAT.Satisfiable (assemble s.1 (reports s)) ↔ Satisfiable s :=
  assemble_sat_for (local_packet_law s) noEmpty ready

def compileFor (s : State) (offer : Support → Option Equations) : Option Equations :=
  if s.2.contains [] then some [impossible] else finish s.1 ((regions s.2).map offer)

theorem compile_for_exact {s : State} {offer : Support → Option Equations} {g : Equations}
    (sound : PacketsExact s offer) (hit : compileFor s offer = some g) :
    XORSAT.Satisfiable g ↔ Satisfiable s := by
  by_cases dead : s.2.contains [] = true
  · have empty : ([] : Clause Nat) ∈ s.2 := List.contains_iff_mem.mp dead
    obtain rfl : [impossible] = g := by simpa only [compileFor,dead,ite_true,Option.some.injEq] using hit
    constructor
    · rintro ⟨a,model⟩
      have no : impossible.Holds a := model impossible List.mem_cons_self
      simp [impossible,AffineEquation.Holds] at no
    · rintro ⟨a,_,model⟩
      have no := (CNF.eval_eq_true_iff ..).mp model [] empty
      simp at no
  · have clear : ([] : Clause Nat) ∉ s.2 := fun listed => dead (List.contains_iff_mem.mpr listed)
    by_cases all : ((regions s.2).map offer).all Option.isSome = true
    · obtain rfl : assemble s.1 ((regions s.2).map offer) = g := by
        simpa only [compileFor,ite_eq_right dead,finish,all,ite_true,Option.some.injEq] using hit
      exact assemble_sat_for sound clear all
    · simp only [compileFor,ite_eq_right dead,finish,ite_eq_right all,reduceCtorEq] at hit

theorem compile_exact {s : State} {g : Equations} (hit : compile s = some g) :
    XORSAT.Satisfiable g ↔ Satisfiable s :=
  compile_for_exact (local_packet_law s) hit

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨g,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (XORSAT.solve_eq_true_iff _).trans ((compile_exact found).trans (BatchRepair.expose_sat s))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface
