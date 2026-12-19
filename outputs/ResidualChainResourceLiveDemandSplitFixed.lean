import ResidualChainResourceLiveDemandSplitLocal
import ResidualChainResourceLiveDemandNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split

open Cslib.Logic.PL

set_option maxHeartbeats 650000

private theorem menu_injective : Function.Injective menu := by
  intro r s same
  have lists := congrArg List.reverse same
  simp only [menu,List.reverse_reverse] at lists
  exact (Function.Injective.list_map (fun _ _ eq => Hardness.ticket_eq eq)) lists

private theorem ticket_eval (a : Nat → Bool) (l : Literal Nat) : Hardness.ticketModel a (Hardness.ticket l) = l.eval a := by
  have code : Hardness.ticket l / 2 = Nat.pair l.1 (if l.2 then 1 else 0) := by
    unfold Hardness.ticket
    omega
  rcases l with ⟨x,b⟩
  cases b <;> simp [Hardness.ticketModel,code,Nat.unpair_pair,Literal.eval]

private theorem menu_holds (a : Nat → Bool) (r : Clause Nat) :
    DemandTrim.Holds (Hardness.ticketModel a) (menu r) ↔ r.eval a = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨x,hx,on⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact ⟨l,hl,by simpa [ticket_eval,Literal.eval] using on⟩
  · rintro ⟨l,hl,on⟩
    exact ⟨Hardness.ticket l,List.mem_reverse.mpr (List.mem_map_of_mem hl),by simp [ticket_eval,Literal.eval,on]⟩

private theorem ticket_table (g : CNF Nat) (a : Nat → Bool) :
    (collisionTable (Hardness.encode g)).eval (Hardness.ticketModel a) = true := by
  rw [Hardness.table_encode]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  cases h : a x <;> simp [Hardness.conflict,Clause.eval_cons,Literal.eval,ticket_eval,h]

private theorem run_stays (table : CNF Nat) (rows queue : Entries)
    (h : ∀ p ∈ queue, BinaryDemand.discharge table (witnesses rows p) p.1 = false) : run table queue rows = rows := by
  induction queue with
  | nil => rfl
  | cons z todo ih =>
    have drop := h z (List.mem_cons_self ..)
    change run table todo (cut table rows z) = rows
    rw [cut,drop,ite_eq_right Bool.false_ne_true]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem all_targets_retained {g : CNF Nat} (unique : g.Nodup) (localProof : localWitnesses g) :
    LiveDemand.trimmed (Hardness.encode g) = demands (Hardness.encode g) := by
  let rows := demands (Hardness.encode g)
  let pool := rows.zipIdx
  let table := collisionTable (Hardness.encode g)
  have exactRows : rows = g.map menu := Hardness.demands_encode g
  have rowUnique : rows.Nodup := by rw [exactRows]; exact unique.map menu_injective
  have tagUnique : pool.Nodup := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd rows)
  have injective : ∀ p ∈ pool,∀ q ∈ pool,p.1 = q.1 → p = q :=
    (List.nodup_map_iff_inj_on tagUnique).mp (by simpa only [pool,List.zipIdx_map_fst] using rowUnique)
  have noCut : ∀ p ∈ pool, BinaryDemand.discharge table (witnesses pool p) p.1 = false := by
    intro p hp
    have has : p.1 ∈ g.map menu := exactRows ▸ List.fst_mem_of_mem_zipIdx hp
    obtain ⟨t,ht,atT⟩ := List.mem_map.mp has
    obtain ⟨a,denied,safe⟩ := localProof t ht
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have available : ∀ q ∈ witnesses pool p,
        (BinaryDemand.outside p.1 q).length ≤ 2 → DemandTrim.Holds (Hardness.ticketModel a) q := by
      intro q hq narrow
      obtain ⟨z,used,eq⟩ := List.mem_map.mp hq
      have member : z ∈ pool ∧ z.2 ≠ p.2 := by simpa [others,bne_iff_ne] using used
      have here : z.1 ∈ g.map menu := exactRows ▸ List.fst_mem_of_mem_zipIdx member.1
      obtain ⟨r,hr,atR⟩ := List.mem_map.mp here
      have other : r ≠ t := by
        intro same
        have eqRows : z.1 = p.1 := by rw [← atR,← atT,same]
        exact member.2 (congrArg Prod.snd (injective z member.1 p hp eqRows))
      rw [← eq,← atR,menu_holds]
      apply safe r hr other
      rw [atT,atR,eq]
      exact narrow
    have bad := (BinaryDemand.discharge_exact (Hardness.encode g) _ _).mp yes (Hardness.ticketModel a)
      (ticket_table g a) available
    rw [← atT,menu_holds] at bad
    exact Bool.false_ne_true (denied.symm.trans bad)
  change (run table pool pool).map Prod.fst = rows
  rw [run_stays table pool pool noCut]
  exact List.zipIdx_map_fst 0 rows

def encode (f : CNF Nat) : CNF Nat := Hardness.encode (split f)

theorem encode_fixed (f : CNF Nat) (well : f.IsExactThreeDistinct) :
    LiveDemand.trimmed (encode f) = demands (encode f) :=
  all_targets_retained (split_nodup f well) (split_local f well)

theorem encode_sat (f : CNF Nat) : (encode f).Satisfiable ↔ f.Satisfiable :=
  (Hardness.encode_sat (split f)).trans (split_sat f)

theorem encode_menus (f : CNF Nat) (well : f.IsExactThreeDistinct) {r : List Nat} (hr : r ∈ demands (encode f)) :
    r.length = 3 ∨ r.length = 2 := by
  rw [encode,Hardness.demands_encode] at hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  simpa only [List.length_reverse,List.length_map] using split_width f well hc

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split
