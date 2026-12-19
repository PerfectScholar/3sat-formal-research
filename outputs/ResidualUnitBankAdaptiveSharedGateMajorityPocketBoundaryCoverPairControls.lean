import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverPair

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.Controls

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth ProjectionWidth.RelativeBorder
open Shortening (Lit)

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

def modeLinks : CNF Nat := [[(1,false),(0,false)],[(2,false),(0,false)],[(3,false),(0,true)],[(4,false),(0,true)]]

def background : CNF Nat := modeLinks ++ (List.range 8).flatMap fun i =>
  (List.range 4).map fun j => [(5+i,false),(1+j,i/2 == j)]

def wide : Clause Nat := [(5,true),(6,true),(7,true),(8,true),(9,true),(10,true),(11,true),(12,true)]

def source : CNF Nat := background ++ [wide]

def ports : List Nat := List.range 13

def raw : CNF Nat := background ++
  [[(5,true),(6,true),(13,true)],[(13,false),(7,true),(14,true)],[(14,false),(8,true),(15,true)],
   [(15,false),(9,true),(16,true)],[(16,false),(10,true),(17,true)],[(17,false),(11,true),(12,true)]]

def packet : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],
   [(1,false),(5,true),(6,true)],[(2,false),(7,true),(8,true)],
   [(3,false),(9,true),(10,true)],[(4,false),(11,true),(12,true)]]

def pinnedPacket : CNF Nat := modeLinks ++
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],[(1,false)],[(2,false)],[(3,false)],[(4,false)]]

private def mode (b : Bool) (v : Nat) : Bool := (v == 0) && b
private def seed (i : Fin 8) (v : Nat) : Bool := ((v == 0) && decide (4 ≤ i.val)) || v == 1+i.val/2 || v == 5+i.val

theorem collapse_from_raw : SparseClosure.close (ports,raw) = source := by decide +kernel

private theorem prepared_background : (prepare source).binary = background := by decide +kernel
private theorem seed_source (i : Fin 8) : source.eval (seed i) = true := by revert i; decide +kernel

private def visibleRow (b : Bool) (xs : List (Fin 13)) : Clause Nat := xs.map fun x => (x.val,!(mode b x.val))

private abbrev Hits (b : Bool) (xs : List (Fin 13)) : Prop := ∀ i : Fin 8,(visibleRow b xs).eval (seed i) = true

private theorem no_empty (b : Bool) : ¬ Hits b [] := by revert b; decide +kernel
private theorem no_unit (b : Bool) (x : Fin 13) : ¬ Hits b [x] := by revert b x; decide +kernel
private theorem no_pair (b : Bool) (x y : Fin 13) : ¬ Hits b [x,y] := by revert b x y; decide +kernel

-- The guard covers four seeds of the opposite mode. Each switch covers
-- two seeds and each trigger one, so covering all eight needs the guard
-- and both switches of the mode excluded by the clause.
private theorem three_switches (b : Bool) (x y z : Fin 13) :
    Hits b [x,y,z] → (x.val < 5 ∧ y.val < 5 ∧ z.val < 5) ∧
      (x.val = 0 ∨ y.val = 0 ∨ z.val = 0) := by
  revert b x y z
  decide +kernel

private theorem short_hits (b : Bool) (xs : List (Fin 13)) (small : xs.length ≤ 3) (hit : Hits b xs) :
    xs.length = 3 ∧ (∀ x ∈ xs,x.val < 5) ∧ ∃ x ∈ xs,x.val = 0 := by
  rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · exact (no_empty b hit).elim
  · exact (no_unit b x hit).elim
  · exact (no_pair b x y hit).elim
  · cases rest with
    | nil =>
      obtain ⟨⟨hx,hy,hz⟩,guard⟩ := three_switches b x y z hit
      refine ⟨rfl,?_,?_⟩
      · intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
      · rcases guard with selected | selected | selected
        · exact ⟨x,by simp,selected⟩
        · exact ⟨y,by simp,selected⟩
        · exact ⟨z,by simp,selected⟩
    | cons u tail => simp at small; omega

private theorem cover_shape (b : Bool) (d : Clause Nat) (small : d.length ≤ 3)
    (scope : ∀ l ∈ d,l.1 < 13) (miss : d.eval (mode b) = false)
    (hit : ∀ i : Fin 8,d.eval (seed i) = true) :
    d.length = 3 ∧ (∀ l ∈ d,l.1 < 5) ∧ ∃ l ∈ d,l.1 = 0 := by
  have signs (l : Lit) (hl : l ∈ d) : (!(mode b l.1)) = l.2 := by
    have different : mode b l.1 ≠ l.2 := fun on => Bool.false_ne_true
      (miss.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,on⟩))
    cases a : mode b l.1 <;> cases sign : l.2 <;> simp_all
  let label (l : Lit) : Fin 13 := ⟨l.1 % 13,Nat.mod_lt _ (by decide)⟩
  let xs := d.map label
  have restored : visibleRow b xs = d := by
    unfold visibleRow xs
    rw [List.map_map]
    calc
      _ = d.map id := List.map_congr_left fun l hl => by
        have name : (label l).val = l.1 := Nat.mod_eq_of_lt (scope l hl)
        exact Prod.ext name (by dsimp only [Function.comp_apply,id_eq]; rw [name]; exact signs l hl)
      _ = d := List.map_id d
  obtain ⟨size,names,x,hx,guard⟩ := short_hits b xs (by simpa [xs] using small) (fun i => by rw [restored]; exact hit i)
  refine ⟨by simpa [xs] using size,?_,?_⟩
  · intro l hl
    have known := names (label l) (List.mem_map_of_mem hl)
    simpa [label,Nat.mod_eq_of_lt (scope l hl)] using known
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact ⟨l,hl,by simpa [label,Nat.mod_eq_of_lt (scope l hl)] using guard⟩

private abbrev Context : CNF Nat := (prepare source).binary ++ One.consequences (prepare source,wide)

private abbrev Residual : CNF Nat := Context.restrictList (pins wide)

private theorem rejected_shape (b : Bool) {d : Clause Nat} (used : d ∈ Context) (miss : d.eval (mode b) = false) :
    d.length = 3 ∧ (∀ l ∈ d,l.1 < 5) ∧ ∃ l ∈ d,l.1 = 0 := by
  rcases List.mem_append.mp used with binary | covered
  · have yes : background.eval (mode b) = true := by cases b <;> decide +kernel
    rw [prepared_background] at binary
    exact (Bool.false_ne_true (miss.symm.trans ((CNF.eval_eq_true_iff ..).mp yes d binary))).elim
  · have entry := List.mem_filter.mp covered
    have scope := (catalogue_exact source.distinctVars d).mp entry.1
    have names : ∀ v ∈ source.distinctVars,v < 13 := by decide +kernel
    have necessary : BinarySubclause.Entails (BinaryClauseMinimum.background source ++ [wide]) d :=
      covers_sound (BinaryClauseMinimum.background_thin source) entry.2
    have exact_ : BinaryClauseMinimum.background source ++ [wide] = source := congrArg (· ++ [wide]) prepared_background
    rw [exact_] at necessary
    exact cover_shape b d scope.1 (fun l hl => names _ (scope.2 l hl)) miss (fun i => necessary _ (seed_source i))

private theorem untouched (d : Clause Nat) (scope : ∀ l ∈ d,l.1 < 5) :
    CNF.restrictList [d] (pins wide) = [d] := by
  have outside (l : Lit) (used : l ∈ pins wide) : l.1 ∉ CNF.vars ([d] : CNF Nat) := by
    intro present
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp present
    obtain rfl := List.mem_singleton.mp hr
    have small := scope (l.1,b) hb
    have large : ∀ t ∈ pins wide,5 ≤ t.1 := by decide +kernel
    exact (Nat.not_le_of_lt small) (large l used)
  generalize eq : pins wide = ps at outside ⊢
  clear eq
  induction ps with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.restrictList_cons,CNF.restrict_eq_self_of_notMem_vars (outside l List.mem_cons_self)]
    exact ih (fun t ht => outside t (List.mem_cons_of_mem _ ht))

private theorem origin {g : CNF Nat} {d : Clause Nat} (ps : Clause Nat) (used : d ∈ g.restrictList ps) :
    ∃ e ∈ g,d ∈ CNF.restrictList [e] ps := by
  induction ps generalizing g with
  | nil => exact ⟨d,used,by simp⟩
  | cons p ps ih =>
    obtain ⟨mid,hm,kept⟩ := ih used
    obtain ⟨e,he,hp,shape⟩ := CNF.mem_restrict.mp hm
    have on : mid ∈ CNF.restrict [e] p.1 p.2 := CNF.mem_restrict.mpr ⟨e,by simp,hp,shape⟩
    have sub : ([mid] : CNF Nat) ⊆ CNF.restrict [e] p.1 p.2 := by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact on
    exact ⟨e,he,Probe.SupportClosure.LinearSeeds.restrictList_mono sub ps kept⟩

private theorem agrees (b : Bool) : ∀ l ∈ pins wide,mode b l.1 = l.2 := by cases b <;> decide +kernel

private theorem survives {e d : Clause Nat} (b : Bool) (kept : d ∈ CNF.restrictList [e] (pins wide))
    (good : e.eval (mode b) = true) : d.eval (mode b) = true := by
  have restricted : (CNF.restrictList [e] (pins wide)).eval (mode b) = true := by
    rw [restrict_eval_of_agrees _ _ _ (agrees b)]
    simpa [CNF.eval_cons] using good
  exact (CNF.eval_eq_true_iff ..).mp restricted d kept

private theorem binary_models (b : Bool) : (HornHull.binaryPart Residual).eval (mode b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  obtain ⟨inResidual,binary⟩ := List.mem_filter.mp hd
  have thin : d.length ≤ 2 := of_decide_eq_true binary
  obtain ⟨e,he,kept⟩ := origin (pins wide) inResidual
  by_cases good : e.eval (mode b) = true
  · exact survives b kept good
  · obtain ⟨size,scope,_⟩ := rejected_shape b he (Bool.eq_false_iff.mpr good)
    rw [untouched e scope] at kept
    obtain rfl := List.mem_singleton.mp kept
    omega

private theorem one_row_model {d : Clause Nat} (used : d ∈ Residual) :
    ∃ b : Bool,d.eval (mode b) = true := by
  obtain ⟨e,he,kept⟩ := origin (pins wide) used
  by_cases good : e.eval (mode false) = true
  · exact ⟨false,survives false kept good⟩
  · obtain ⟨_,_,l,hl,guard⟩ := rejected_shape false he (Bool.eq_false_iff.mpr good)
    have signs : l.2 = true := by
      cases eq : l.2
      · exfalso
        exact good ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [mode,eq]⟩)
      · rfl
    have value : mode true l.1 = l.2 := by simp [mode,guard,signs]
    exact ⟨true,survives true kept ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,value⟩)⟩

theorem previous_certificate_declines : One.certify (prepare source,wide) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (One.check_iff Residual).mp yes with no | ⟨d,used,no⟩
  · exact no ⟨mode false,binary_models false⟩
  · obtain ⟨b,hd⟩ := one_row_model used
    exact no ⟨mode b,by simp [CNF.eval_append,CNF.eval_cons,binary_models b,hd]⟩

theorem packet_in_catalogue : packet ⊆ One.consequences (prepare source,wide) := by
  intro d used
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply List.mem_filter.mpr
    constructor
    · exact (catalogue_exact ..).mpr (by decide +kernel)
    · decide +kernel

theorem packet_restricted : (background ++ packet).restrictList (pins wide) = pinnedPacket := by decide +kernel

theorem one_declines_packet : One.check pinnedPacket = false := by decide +kernel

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

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.Controls
