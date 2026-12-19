import ResidualTwoTerminalEquality
import ResidualNAEWireNative

/-! Simultaneously delete every transparent singleton certified on the original CNF. -/
namespace CanonicalResidual.TwoTerminal.TransparentSingleton

open Cslib.Logic.PL Cslib.Complexity

def Free (f : CNF Nat) (v : Nat) : Prop :=
  ∀ a : Nat → Bool, ∃ b : Nat → Bool,
    (∀ w ∉ [v], b w = a w) ∧ (localRows f [v]).eval b = true

theorem free_subset {f g : CNF Nat} {v : Nat} (sub : g ⊆ f) (free : Free f v) : Free g v := by
  intro a
  obtain ⟨b,agree,model⟩ := free a
  refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨old,hit⟩ := mem_local.mp hr
  exact (CNF.eval_eq_true_iff ..).mp model r (mem_local.mpr ⟨sub old,hit⟩)

theorem outside_subset (f : CNF Nat) (names : Names) : outsideRows f names ⊆ f :=
  fun _ h => (mem_outside.mp h).1

theorem outside_cons (f : CNF Nat) (v : Nat) (xs : Names) :
    outsideRows f (v :: xs) = outsideRows (outsideRows f [v]) xs := by
  simp only [outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  have hit : touches (v :: xs) r = (touches [v] r || touches xs r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [touches_iff,Bool.or_eq_true,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨l,hl,one | tail⟩
      · exact .inl ⟨l,hl,one⟩
      · exact .inr ⟨l,hl,tail⟩
    · rintro (⟨l,hl,one⟩ | ⟨l,hl,tail⟩)
      · exact ⟨l,hl,.inl one⟩
      · exact ⟨l,hl,.inr tail⟩
  rw [hit]
  cases touches [v] r <;> cases touches xs r <;> decide

theorem outside_exact {f : CNF Nat} {names : Names} (each : ∀ v ∈ names, Free f v) (a : Nat → Bool) :
    (outsideRows f names).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ names, b v = a v) ∧ f.eval b = true := by
  induction names generalizing f a with
  | nil =>
    have empty : outsideRows f [] = f := by
      apply List.filter_eq_self.mpr
      intro r _
      cases hit : touches [] r
      · rfl
      · obtain ⟨_,_,h⟩ := (touches_iff [] r).mp hit
        exact (List.not_mem_nil h).elim
    rw [empty]
    exact ⟨fun h => ⟨a,fun _ _ => rfl,h⟩,fun ⟨b,same,valid⟩ => by
      have agreement : b = a := funext (fun v => same v (by simp))
      exact agreement ▸ valid⟩
  | cons v rest ih =>
    let g := outsideRows f [v]
    have free := each v List.mem_cons_self
    have weak : ∀ w ∈ rest, Free g w := fun w hw =>
      free_subset (outside_subset f [v]) (each w (List.mem_cons_of_mem _ hw))
    have one (w : Nat → Bool) : g.eval w = true ↔
        ∃ b : Nat → Bool, (∀ u ∉ [v], b u = w u) ∧ f.eval b = true := by
      have extra : CNF.eval w ([] : CNF Nat) = true ↔
          ∃ b : Nat → Bool, (∀ u ∉ [v], b u = w u) ∧ (localRows f [v]).eval b = true :=
        ⟨fun _ => free w,fun _ => rfl⟩
      simpa only [List.append_nil,g] using combine_exact w extra
    rw [outside_cons,ih weak]
    constructor
    · rintro ⟨w,outer,model⟩
      obtain ⟨b,inner,original⟩ := (one w).mp model
      refine ⟨b,fun x off => ?_,original⟩
      exact (inner x (fun h => off (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))).trans
        (outer x (fun h => off (List.mem_cons_of_mem _ h)))
    · rintro ⟨b,same,model⟩
      let w (u : Nat) := if u = v then a u else b u
      refine ⟨w,?_ ,(one w).mpr ⟨b,?_,model⟩⟩
      · intro x off
        by_cases h : x = v
        · simp [w,h]
        · simpa [w,h] using same x (fun present => (List.mem_cons.mp present).elim h off)
      · intro x off
        have h : x ≠ v := fun eq => off (List.mem_singleton.mpr eq)
        simp [w,h]

def passes (f : CNF Nat) (q : Region) : Bool := valid 1 f q && (summary 1 f q.1 q.2).isEmpty

def removedNames (f : CNF Nat) : Names :=
  ((candidates 1 f).filter (passes f)).flatMap Prod.snd

def prune (f : CNF Nat) : CNF Nat := outsideRows f (removedNames f)

theorem removed_iff {f : CNF Nat} {v : Nat} : v ∈ removedNames f ↔
    ∃ q ∈ candidates 1 f, Allowed f 1 q.1 [v] ∧ q.2 = [v] ∧ summary 1 f q.1 [v] = [] := by
  constructor
  · intro seen
    obtain ⟨q,hq,inside⟩ := List.mem_flatMap.mp seen
    obtain ⟨listed,test⟩ := List.mem_filter.mp hq
    unfold passes at test
    obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
    have ok := (valid_iff ..).mp ok
    have size := ok.2.2.2.2.2.1
    have one : q.2.length = 1 := by
      have le := List.length_pos_of_mem inside
      omega
    obtain ⟨w,e⟩ := List.length_eq_one_iff.mp one
    have eq : q.2 = [v] := by
      rw [e] at inside ⊢
      simp [List.mem_singleton.mp inside]
    exact ⟨q,listed,eq ▸ ok,eq,eq ▸ List.isEmpty_iff.mp empty⟩
  · rintro ⟨q,listed,ok,eq,empty⟩
    apply List.mem_flatMap.mpr
    refine ⟨q,List.mem_filter.mpr ⟨listed,?_⟩,by simp [eq]⟩
    exact Bool.and_eq_true_iff.mpr ⟨(valid_iff ..).mpr (eq.symm ▸ ok),by simp [eq,empty]⟩

theorem removed_free {f : CNF Nat} {v : Nat} (found : v ∈ removedNames f) : Free f v := by
  obtain ⟨q,_,ok,_,empty⟩ := removed_iff.mp found
  intro a
  exact (summary_exact ok a).mp (by rw [empty]; rfl)

theorem prune_exact (f : CNF Nat) (a : Nat → Bool) : (prune f).eval a = true ↔
    ∃ b : Nat → Bool, (∀ v ∉ removedNames f, b v = a v) ∧ f.eval b = true :=
  outside_exact (fun _ => removed_free) a

theorem prune_sat (f : CNF Nat) : (prune f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (prune_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(prune_exact f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

theorem prune_numVars (f : CNF Nat) : (prune f).numVars + (removedNames f).toFinset.card ≤ f.numVars := by
  have live : (removedNames f).toFinset ⊆ f.distinctVars.toFinset := by
    intro v hv
    obtain ⟨_,_,ok,_,_⟩ := removed_iff.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (ok.2.2.2.2.1 List.mem_cons_self)
  have kept : ∀ v ∈ (prune f).distinctVars.toFinset,
      v ∈ f.distinctVars.toFinset ∧ v ∉ (removedNames f).toFinset := by
    intro v hv
    obtain ⟨r,hr,b,l⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    exact ⟨List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_outside.mp hr).1,b,l⟩)),
      fun hit => (mem_outside.mp hr).2 (v,b) l (List.mem_toFinset.mp hit)⟩
  have sub : (prune f).distinctVars.toFinset ∪ (removedNames f).toFinset ⊆ f.distinctVars.toFinset :=
    Finset.union_subset (fun v h => (kept v h).1) live
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun v h => (kept v h).2))] at bound
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using bound

open Cslib Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames

private theorem passes_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => passes p.1 p.2) (encPair encCNF encRegion) encBool := by
  have empty : ComputableInPolyTime (fun g : CNF Nat => g.isEmpty) encCNF encBool := by
    apply (beq id' (const ([] : CNF Nat))).of_enc_eq
    intro g
    cases g <;> rfl
  exact bool_and' (valid_poly 1) (empty.comp (summary_poly 1))

private theorem removedNames_poly : ComputableInPolyTime removedNames encCNF encNames := by
  have hits := filterWithInput (candidates_poly 1) passes_poly
  have gather := NAE.listFlatMap_poly (snd encEnds encNames)
  exact (gather.comp hits).of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encCNF encCNF := by
  exact (outsideRows_poly.comp (id'.prod removedNames_poly)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.TwoTerminal.TransparentSingleton

#print axioms CanonicalResidual.TwoTerminal.TransparentSingleton.outside_exact
#print axioms CanonicalResidual.TwoTerminal.TransparentSingleton.prune_numVars
#print axioms CanonicalResidual.TwoTerminal.TransparentSingleton.prune_poly
