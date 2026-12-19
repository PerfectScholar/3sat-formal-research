import ResidualAffineBinaryPackets
import ResidualBinaryTorsoPathCycle

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn Equations)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions componentQuery region_closed region_agree region_cover)

local notation "value" => GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear

def offset (s : State) : Nat := BinaryTorsoPath.Cycle.fresh s.2 + (XORSAT.labels s.1).sum

def ports (s : State) (ns : Support) : PortPair :=
  let left := offset s + 2 * ns.headD 0
  (left,left+1)

def offer (s : State) (ns : Support) : Option State :=
  let background := BoardProjection.projected s.1 ns
  summarize (background,localRows s.2 ns) (ports s ns) (interfaceFor s.1 ns background)

def reports (s : State) : List (Option State) := (regions s.2).map (offer s)

def assemble (g : Equations) (replies : List (Option State)) : State :=
  let payload := replies.filterMap id
  (g ++ payload.flatMap Prod.fst,payload.flatMap Prod.snd)

def finish (g : Equations) (replies : List (Option State)) : Option State :=
  if replies.all Option.isSome then some (assemble g replies) else none

def compile (s : State) : Option State :=
  if s.2.contains [] then some ([impossible],[]) else finish s.1 (reports s)

private theorem head_in_region {f : CNF Nat} {ns : Support} (seen : ns ∈ regions f) : ns.headD 0 ∈ ns := by
  have catalogued : ns ∈ Components.catalogue (componentQuery f) := Components.discover_mem.mp seen
  obtain ⟨root,active,eq⟩ := Cofactor.Blocks.block_cases catalogued
  have used : root ∈ ns := eq ▸ Components.seed_hit active
  cases ns with
  | nil => exact (List.not_mem_nil used).elim
  | cons a rest => exact List.mem_cons_self

private theorem labels_below {s : State} {v : Nat} (seen : v ∈ XORSAT.labels s.1) : v < offset s := by
  have bounded (vs : List Nat) (used : v ∈ vs) : v ≤ vs.sum := by
    induction vs with
    | nil => exact (List.not_mem_nil used).elim
    | cons x rest ih =>
      rcases List.mem_cons.mp used with rfl | tail
      · simp
      · have lower := ih tail
        simp only [List.sum_cons]
        omega
  have positive := Nat.zero_lt_succ s.2.vars.sum
  have h := bounded _ seen
  unfold offset BinaryTorsoPath.Cycle.fresh
  omega

private theorem names_old {g : Equations} {ns : Support} {e : Eqn}
    (picked : e ∈ BoardProjection.interface g ns) : e.vars ⊆ XORSAT.labels g := by
  have listed : e ∈ (g.map (fragment ns)).reverse :=
    (AffineRelativeBasis.select_sublist (directions (BoardProjection.projected g ns)) (g.map (fragment ns))).subset picked
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp listed)
  exact fun v hv => XORSAT.mem_labels.mpr ⟨r,used,(List.mem_filter.mp hv).1⟩

private theorem report_exists {s : State} (ready : (reports s).all Option.isSome = true)
    {ns : Support} (active : ns ∈ regions s.2) : ∃ p, offer s ns = some p :=
  Option.isSome_iff_exists.mp (List.all_eq_true.mp ready _ (List.mem_map_of_mem active))

private theorem kept_report {s : State} {p : State} :
    p ∈ (reports s).filterMap id ↔ ∃ ns ∈ regions s.2, offer s ns = some p := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨entry,seen,rfl⟩
    obtain ⟨ns,active,eq⟩ := List.mem_map.mp seen
    exact ⟨ns,active,eq⟩
  · rintro ⟨ns,active,got⟩
    exact ⟨offer s ns,List.mem_map_of_mem active,got⟩

private theorem slot_data {s : State} {ns : Support} {p : State} (hit : offer s ns = some p) :
    (BoardProjection.interface s.1 ns).length ≤ 2 ∧
      p.1 = (wires (ports s ns) (BoardProjection.interface s.1 ns)).map link :=
  ⟨(summarize_sections hit).1,(summarize_sections hit).2.1⟩

private theorem restored {s : State} {a : Nat → Bool} (base : s.1.Holds a)
    (clear : ([] : Clause Nat) ∉ s.2)
    (picks : ∀ ns ∈ regions s.2, ∃ b, (BoardProjection.projected s.1 ns).Holds b ∧
      (localRows s.2 ns).eval b = true ∧ ∀ e ∈ BoardProjection.interface s.1 ns, value e.vars a = value e.vars b) :
    Satisfiable s := by
  have fill (todo : List Support) (sub : todo ⊆ regions s.2) (unique : todo.Nodup) :
      ∃ b, s.1.Holds b ∧ (∀ ns ∈ todo,(localRows s.2 ns).eval b = true) ∧
        ∀ v, (∀ ns ∈ todo,v ∉ ns) → b v = a v := by
    induction todo with
    | nil => exact ⟨a,base,fun _ h => (List.not_mem_nil h).elim,fun _ _ => rfl⟩
    | cons ns rest ih =>
      have active : ns ∈ regions s.2 := sub List.mem_cons_self
      have apart := (List.nodup_cons.mp unique).1
      have subRest : rest ⊆ regions s.2 := fun _ h => sub (List.mem_cons_of_mem _ h)
      obtain ⟨old,oldBase,done,untouched⟩ := ih subRest (List.nodup_cons.mp unique).2
      obtain ⟨b,projected,good,charges⟩ := picks ns active
      have matchOld (e : Eqn) (used : e ∈ BoardProjection.interface s.1 ns) :
          value e.vars old = value e.vars b := by
        have equal : e.vars.map old = e.vars.map a := List.map_congr_left fun v hv =>
          untouched v fun ms hm seen => apart ((region_agree active (subRest hm)
            ((interface_for_scope used).2 hv) seen).symm ▸ hm)
        exact (congrArg List.sum equal).trans (charges e used)
      have valid := (BoardProjection.patch_exact oldBase projected).mpr matchOld
      have onNew : (localRows s.2 ns).eval (patch ns old b) = true :=
        (CNF.eval_congr (fun v hv => by
          obtain ⟨r,hr,pol,hl⟩ := CNF.mem_vars.mp hv
          exact ite_eq_left (List.contains_iff_mem.mpr (region_closed active hr hl)))).trans good
      refine ⟨patch ns old b,valid,?_,?_⟩
      · intro ms present
        by_cases same : ms = ns
        · rwa [same]
        · have oldMember := (List.mem_cons.mp present).resolve_left same
          have keep : (localRows s.2 ms).eval (patch ns old b) = (localRows s.2 ms).eval old := by
            apply CNF.eval_congr
            intro v hv
            obtain ⟨r,hr,pol,hl⟩ := CNF.mem_vars.mp hv
            have resides : v ∈ ms := region_closed (subRest oldMember) hr hl
            exact ite_eq_right (fun inside => same (region_agree (subRest oldMember) active
              resides (List.contains_iff_mem.mp inside)))
          exact keep.trans (done ms oldMember)
      · intro v avoid
        have notHere := avoid ns List.mem_cons_self
        exact (ite_eq_right (fun h => notHere (List.contains_iff_mem.mp h))).trans
          (untouched v (fun ms hm => avoid ms (List.mem_cons_of_mem _ hm)))
  obtain ⟨b,valid,complete,_⟩ := fill (regions s.2) (fun _ h => h) (Components.discover_nodup _)
  refine ⟨b,valid,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil r (fun h => clear (h ▸ used))
  obtain ⟨ns,active,touches⟩ := region_cover (CNF.mem_vars.mpr ⟨r,used,l.2,seen⟩)
  exact (CNF.eval_eq_true_iff ..).mp (complete ns active) r (mem_local.mpr ⟨used,l,seen,touches⟩)

theorem assemble_sat {s : State} (ready : (reports s).all Option.isSome = true)
    (clear : ([] : Clause Nat) ∉ s.2) : Satisfiable (assemble s.1 (reports s)) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,full,summary⟩
    have base : s.1.Holds a := fun e used => full e (List.mem_append_left _ used)
    apply restored base clear
    intro ns active
    obtain ⟨p,hit⟩ := report_exists ready active
    have inList := kept_report.mpr ⟨ns,active,hit⟩
    have wired : p.1.Holds a := fun e used => full e
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,inList,used⟩))
    have passes : p.2.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp summary r (List.mem_flatMap.mpr ⟨p,inList,used⟩)
    exact (summarize_exact hit wired).mp passes
  · rintro ⟨a,base,ordinary⟩
    let family (ns : Support) := wires (ports s ns) (BoardProjection.interface s.1 ns)
    let all := (regions s.2).flatMap family
    let chosen (v : Nat) := all.find? (fun w => w.1 == v)
    let b (v : Nat) := ((chosen v).map (fun w => value w.2.vars a)).getD (a v)
    have low (w : Wire) (used : w ∈ all) : offset s ≤ w.1 := by
      obtain ⟨ns,_,seen⟩ := List.mem_flatMap.mp used
      have h := wire_name seen
      simp only [ports] at h
      omega
    have sameOld (v : Nat) (seen : v ∈ XORSAT.labels s.1) : b v = a v := by
      cases found : chosen v with
      | none => simp [b,found]
      | some w =>
        have inAll := List.mem_of_find?_eq_some found
        have enough : (w.1 == v) = true := List.find?_some (p := fun z : Wire => z.1 == v) found
        have hit : w.1 = v := beq_iff_eq.mp enough
        have lt := labels_below seen
        have below := low w inAll
        omega
    have preserves (e : Eqn) (scope : e.vars ⊆ XORSAT.labels s.1) :
        value e.vars b = value e.vars a :=
      congrArg List.sum (List.map_congr_left fun v hv => sameOld v (scope hv))
    have unique {w u : Wire} (hw : w ∈ all) (hu : u ∈ all) (eq : w.1 = u.1) : w = u := by
      obtain ⟨ns,active,wn⟩ := List.mem_flatMap.mp hw
      obtain ⟨ms,other,um⟩ := List.mem_flatMap.mp hu
      have names1 := wire_name wn
      have names2 := wire_name um
      have headEq : ns.headD 0 = ms.headD 0 := by
        simp only [ports] at names1 names2
        rcases names1 with x | x <;> rcases names2 with y | y <;> omega
      have same := region_agree active other (head_in_region active) (headEq.symm ▸ head_in_region other)
      subst ms
      exact wire_injective (by simp [ports]) wn um eq
    have wired {ns : Support} {p : State} (active : ns ∈ regions s.2) (hit : offer s ns = some p) :
        p.1.Holds b := by
      intro l used
      obtain ⟨cap,links⟩ := slot_data hit
      rw [links] at used
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
      have inAll : w ∈ all := List.mem_flatMap.mpr ⟨ns,active,hw⟩
      have picked : w.2 ∈ BoardProjection.interface s.1 ns :=
        wires_basis (ports s ns) cap ▸ List.mem_map_of_mem hw
      apply (link_exact b w).mpr
      have chosenEq : chosen w.1 = some w := by
        cases found : chosen w.1 with
        | none =>
          have no := (List.find?_eq_none.mp found) w inAll
          simp at no
        | some z =>
          exact congrArg some (unique (List.mem_of_find?_eq_some found) inAll
            (beq_iff_eq.mp (List.find?_some (p := fun z : Wire => z.1 == w.1) found)))
      change ((chosen w.1).map (fun z => value z.2.vars a)).getD (a w.1) = value w.2.vars b
      rw [chosenEq]
      exact (preserves w.2 (names_old picked)).symm
    refine ⟨b,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e used
      rcases List.mem_append.mp used with old | new
      · have eq : value e.vars b = value e.vars a := preserves e (fun v hv => XORSAT.mem_labels.mpr ⟨e,old,hv⟩)
        change value e.vars b = e.rhs
        exact eq.trans (base e old)
      · obtain ⟨p,listed,seen⟩ := List.mem_flatMap.mp new
        obtain ⟨ns,active,hit⟩ := kept_report.mp listed
        exact wired active hit e seen
    · intro r used
      obtain ⟨p,listed,seen⟩ := List.mem_flatMap.mp used
      obtain ⟨ns,active,hit⟩ := kept_report.mp listed
      have original : (localRows s.2 ns).eval a = true := (CNF.eval_eq_true_iff ..).mpr
        (fun row hr => (CNF.eval_eq_true_iff ..).mp ordinary row (mem_local.mp hr).1)
      have passes := (summarize_exact hit (wired active hit)).mpr
        ⟨a,BoardProjection.projected_preserves base ns,original,fun e he => preserves e (names_old he)⟩
      exact (CNF.eval_eq_true_iff ..).mp passes r seen

theorem compile_exact {s t : State} (hit : compile s = some t) : Satisfiable t ↔ Satisfiable s := by
  by_cases empty : s.2.contains [] = true
  · obtain rfl : ([impossible],[]) = t := by simpa only [compile,empty,ite_true,Option.some.injEq] using hit
    constructor
    · rintro ⟨a,bad,_⟩
      have no := bad impossible List.mem_cons_self
      simp [impossible,AffineEquation.Holds] at no
    · rintro ⟨a,_,cnf⟩
      have no := (CNF.eval_eq_true_iff ..).mp cnf [] (List.contains_iff_mem.mp empty)
      simp at no
  · change (if s.2.contains [] then _ else finish s.1 (reports s)) = some t at hit
    rw [ite_eq_right empty] at hit
    unfold finish at hit
    split at hit
    · rename_i ready
      obtain rfl := Option.some.inj hit
      exact assemble_sat ready (fun listed => empty (List.contains_iff_mem.mpr listed))
    · contradiction

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
