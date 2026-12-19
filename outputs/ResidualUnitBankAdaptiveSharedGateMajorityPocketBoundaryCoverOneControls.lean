import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverOne

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.One.Controls

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth ProjectionWidth.RelativeBorder
open Shortening (Lit)

set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

def background : CNF Nat := (List.range 6).flatMap fun i =>
  [[(3+i,false),(0,i/2 == 0)],[(3+i,false),(1,i/2 == 1)],[(3+i,false),(2,i/2 == 2)]]

def wide : Clause Nat := [(3,true),(4,true),(5,true),(6,true),(7,true),(8,true)]

def source : CNF Nat := background ++ [wide]

def ports : List Nat := List.range 9

def raw : CNF Nat := background ++
  [[(3,true),(4,true),(9,true)],[(9,false),(5,true),(10,true)],
   [(10,false),(6,true),(11,true)],[(11,false),(7,true),(8,true)]]

def packet : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],
   [(1,false),(5,true),(6,true)],[(2,false),(7,true),(8,true)]]

private def zero (_ : Nat) : Bool := false
private def seed (i : Fin 6) (v : Nat) : Bool := v == i.val/2 || v == 3+i.val

theorem collapse_from_raw : SparseClosure.close (ports,raw) = source := by decide +kernel

private theorem prepared_background : (prepare source).binary = background := by decide +kernel

private theorem seed_source (i : Fin 6) : source.eval (seed i) = true := by revert i; decide +kernel

private def visibleRow (xs : List (Fin 9)) : Clause Nat := xs.map fun x => (x.val,true)

private abbrev Hits (xs : List (Fin 9)) : Prop := ∀ i : Fin 6,(visibleRow xs).eval (seed i) = true

private theorem no_empty : ¬ Hits [] := by decide +kernel
private theorem no_unit (x : Fin 9) : ¬ Hits [x] := by revert x; decide +kernel
private theorem no_pair (x y : Fin 9) : ¬ Hits [x,y] := by revert x y; decide +kernel

-- Each selector covers the two seeds of its group, and each trigger covers only its own seed.
private theorem three_switches (x y z : Fin 9) :
    Hits [x,y,z] → x.val < 3 ∧ y.val < 3 ∧ z.val < 3 := by
  revert x y z
  decide +kernel

private theorem short_hits (xs : List (Fin 9)) (small : xs.length ≤ 3) (hit : Hits xs) :
    xs.length = 3 ∧ ∀ x ∈ xs,x.val < 3 := by
  rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · exact (no_empty hit).elim
  · exact (no_unit x hit).elim
  · exact (no_pair x y hit).elim
  · cases rest with
    | nil =>
      obtain ⟨hx,hy,hz⟩ := three_switches x y z hit
      refine ⟨rfl,?_⟩
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    | cons u tail => simp at small; omega

private theorem cover_shape (d : Clause Nat) (small : d.length ≤ 3)
    (scope : ∀ l ∈ d,l.1 < 9) (miss : d.eval zero = false)
    (hit : ∀ i : Fin 6,d.eval (seed i) = true) :
    d.length = 3 ∧ ∀ l ∈ d,l.1 < 3 := by
  have pos (l : Lit) (hl : l ∈ d) : l.2 = true := by
    cases h : l.2
    · have impossible : d.eval zero = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,h.symm⟩
      simp [miss] at impossible
    · rfl
  let label (l : Lit) : Fin 9 := ⟨l.1 % 9,Nat.mod_lt _ (by decide)⟩
  let xs := d.map label
  have restored : visibleRow xs = d := by
    unfold visibleRow xs
    rw [List.map_map]
    calc
      _ = d.map id := List.map_congr_left fun l hl =>
        Prod.ext (Nat.mod_eq_of_lt (scope l hl)) (pos l hl).symm
      _ = d := List.map_id d
  obtain ⟨size,names⟩ := short_hits xs (by simpa [xs] using small) (fun i => by
    rw [restored]
    exact hit i)
  exact ⟨by simpa [xs] using size,fun l hl => by
    have known := names (label l) (List.mem_map_of_mem hl)
    simpa [label,Nat.mod_eq_of_lt (scope l hl)] using known⟩

private theorem untouched (d : Clause Nat) (scope : ∀ l ∈ d,l.1 < 3) :
    CNF.restrictList [d] (pins wide) = [d] := by
  have outside (l : Lit) (used : l ∈ pins wide) : l.1 ∉ CNF.vars ([d] : CNF Nat) := by
    intro present
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp present
    obtain rfl := List.mem_singleton.mp hr
    have small := scope (l.1,b) hb
    have large : ∀ t ∈ pins wide,3 ≤ t.1 := by decide +kernel
    exact (Nat.not_le_of_lt small) (large l used)
  generalize eq : pins wide = ps at outside ⊢
  clear eq
  induction ps with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.restrictList_cons,CNF.restrict_eq_self_of_notMem_vars (outside l List.mem_cons_self)]
    exact ih (fun t ht => outside t (List.mem_cons_of_mem _ ht))

private theorem useful_accepts_zero : (useful (prepare source).oracle (prepare source).pool wide).eval zero = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d used
  have entry := List.mem_filter.mp used
  have parts := Bool.and_eq_true_iff.mp entry.2
  have area := (catalogue_exact source.distinctVars d).mp entry.1
  have names : ∀ v ∈ source.distinctVars,v < 9 := by decide +kernel
  have necessary : BinarySubclause.Entails (BinaryClauseMinimum.background source ++ [wide]) d :=
    covers_sound (BinaryClauseMinimum.background_thin source) parts.1
  have exact_ : BinaryClauseMinimum.background source ++ [wide] = source := congrArg (· ++ [wide]) prepared_background
  rw [exact_] at necessary
  by_contra miss
  obtain ⟨cap,small⟩ := cover_shape d area.1 (fun l hl => names _ (area.2 l hl))
    (Bool.eq_false_iff.mpr miss) (fun i => necessary _ (seed_source i))
  have rejects : usable (wide,d) = false := by
    unfold usable
    rw [untouched d small]
    simp [BinaryCells.binary,cap]
  simp [rejects] at parts

theorem previous_certificate_declines : BoundaryCover.certify (prepare source,wide) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have base : (prepare source).binary.eval zero = true := by decide +kernel
  have model : ((prepare source).binary ++ useful (prepare source).oracle (prepare source).pool wide).eval zero = true := by
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨base,useful_accepts_zero⟩
  exact ClauseRefutation.refutes_sound yes model ((BinaryClauseMinimum.false_iff_fits zero wide).mp (by decide +kernel))

theorem packet_in_catalogue : packet ⊆ consequences (prepare source,wide) := by
  intro d used
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  all_goals
    apply List.mem_filter.mpr
    constructor
    · exact (catalogue_exact ..).mpr (by decide +kernel)
    · decide +kernel

theorem packet_restricted : (background ++ packet).restrictList (pins wide) =
    [[(0,true),(1,true),(2,true)],[(0,false)],[(1,false)],[(2,false)]] := by decide +kernel

theorem packet_check : certifyWith ((prepare source,wide),packet) = true := by
  change check (((prepare source).binary ++ packet).restrictList (pins wide)) = true
  rw [prepared_background,packet_restricted]
  decide +kernel

theorem actual_certificate : certify (prepare source,wide) = true :=
  certificate_from_subset (p := (prepare source,wide)) (s := packet) packet_in_catalogue packet_check

theorem packet_exact (a : Nat → Bool) (base : background.eval a = true) :
    packet.eval a = true ↔ wide.eval a = true := by
  constructor
  · intro held
    apply certifyWith_sound packet_check
    rw [CNF.eval_append,Bool.and_eq_true,prepared_background]
    exact ⟨base,held⟩
  · intro held
    have model : (BinaryClauseMinimum.background source ++ [wide]).eval a = true := by
      have left : BinaryClauseMinimum.background source = background := prepared_background
      simp [CNF.eval_append,CNF.eval_cons,left,base,held]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro d used
    exact covers_sound (BinaryClauseMinimum.background_thin source)
      (List.mem_filter.mp (packet_in_catalogue used)).2 a model

theorem actual_rewrite_restores_ternary : ∀ r ∈ rewrite (SparseClosure.close (ports,raw)),r.length ≤ 3 := by
  rw [collapse_from_raw]
  intro d used
  obtain ⟨r,hr,hd⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp hr with old | recent
  · have small (s : Clause Nat) (h : s ∈ background) : s.length ≤ 3 := by
      have yes : ∀ u ∈ background,u.length ≤ 3 := by decide +kernel
      exact yes _ h
    have eq : d = r := by simpa [replace,small r old] using hd
    exact eq ▸ small r old
  · obtain rfl := List.mem_singleton.mp recent
    exact replace_width source wide actual_certificate d hd

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.One.Controls
