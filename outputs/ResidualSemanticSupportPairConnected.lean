import ResidualSemanticSupportPairNetwork
import ResidualSemanticSupportSplitRetagTseitin

namespace CanonicalResidual.SemanticSupport.PairComponents

open Cslib Cslib.Logic.PL Cslib.Complexity

def singleton (v : Nat) (w : Nat) : Bool := w == v

def sparse (f g : CNF Nat) : Bool :=
  g.eval (fun _ => false) || f.distinctVars.any (fun v => g.eval (singleton v))

def finish (p : CNF Nat × CNF Nat) : Option Bool :=
  if p.2.any List.isEmpty then some false
  else if sparse p.1 p.2 then some true else ParityCatalog.attempt p.2

def networkAttempt (f : CNF Nat) : Option Bool := finish (f,project f)

private theorem sparse_model {f g : CNF Nat} (yes : sparse f g = true) : g.Satisfiable := by
  rcases Bool.or_eq_true_iff.mp yes with baseline | witness
  · exact ⟨_,baseline⟩
  · obtain ⟨v,_,hit⟩ := List.any_eq_true.mp witness
    exact ⟨singleton v,hit⟩

private theorem no_model_empty {f : CNF Nat} (h : f.any List.isEmpty = true) : ¬ f.Satisfiable := by
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp h
  obtain rfl := List.isEmpty_iff.mp e
  rintro ⟨a,model⟩
  have falseRow := (CNF.eval_eq_true_iff a f).mp model [] hr
  contradiction

theorem networkAttempt_sound {f : CNF Nat} {b : Bool} (h : networkAttempt f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [← project_sat f]
  change finish (f,project f) = some b at h
  unfold finish at h
  split at h
  · rename_i e
    simp [← Option.some.inj h,no_model_empty e]
  · split at h
    · rename_i yes
      simp [← Option.some.inj h,sparse_model yes]
    · exact ParityCatalog.attempt_sound h

private theorem all_hidden_of_no_payload (f : CNF Nat) (empty : ∀ i : Fin f.length, payload f i = []) :
    ∀ v ∈ f.vars, v ∈ frozen f := by
  intro v hv
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  let k : Fin f.length := ⟨i,hi⟩
  by_contra gone
  have hit : (v,b) ∈ payload f k := by
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa using gone⟩
    change (v,b) ∈ f[i]
    exact eq ▸ hb
  rw [empty k] at hit
  exact List.not_mem_nil hit

theorem networkAttempt_connected (f : CNF Nat)
    (connected : (Multigraph.toSimpleGraph (inputNetwork f).ends).Connected) :
    ∃ b, networkAttempt f = some b := by
  let g := project f
  change ∃ b, finish (f,g) = some b
  by_cases badRow : g.any List.isEmpty = true
  · exact ⟨false,by simp [finish,badRow]⟩
  · suffices found : sparse f g = true by exact ⟨true,by simp [finish,badRow,found]⟩
    by_cases surplus : f.length ≤ (frozen f).length
    · have free := (project_connected f (fun _ => false) connected).mpr (Or.inr surplus)
      simp [sparse,g,free]
    · by_cases existsLit : ∃ i : Fin f.length, ∃ l, l ∈ payload f i
      · obtain ⟨i,⟨v,s⟩,live⟩ := existsLit
        cases s with
        | false =>
          have sat : (payload f i).eval (fun _ => false) = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨(v,false),live,by simp⟩
          have free := (project_connected f (fun _ => false) connected).mpr (Or.inl ⟨i,sat⟩)
          simp [sparse,g,free]
        | true =>
          have sat : (payload f i).eval (singleton v) = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨(v,true),live,by simp [singleton]⟩
          have free := (project_connected f (singleton v) connected).mpr (Or.inl ⟨i,sat⟩)
          have hv : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
            ⟨f.get i,List.get_mem _ _,true,(List.mem_filter.mp live).1⟩)
          exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨v,hv,free⟩))
      · exfalso
        have noLit (i : Fin f.length) : payload f i = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun l h => existsLit ⟨i,l,h⟩
        have hidden := all_hidden_of_no_payload f noLit
        have noVars (v : Nat) (hv : v ∈ g.vars) : False :=
          project_removes f v (hidden v (projectOn_vars _ _ hv)) hv
        have noRows (r : Clause Nat) (hr : r ∈ g) : r = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          rintro ⟨v,s⟩ hit
          exact noVars v (CNF.mem_vars.mpr ⟨r,hr,s,hit⟩)
        have works : g.eval (fun _ => false) = true := by
          apply (CNF.eval_eq_true_iff _ _).mpr
          intro r hr
          have h := List.any_eq_true.mpr ⟨r,hr,List.isEmpty_iff.mpr (noRows r hr)⟩
          exact (badRow h).elim
        rcases (project_connected f (fun _ => false) connected).mp works with ⟨i,h⟩ | h
        · simp [noLit i] at h
        · exact surplus h

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev R := BatchBinary.encRow
private abbrev P := encPair encCNF encCNF

theorem sparse_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => sparse p.1 p.2) P encBool := by
  let T := encPair P encNat
  have baseline := CNF.computableInPolyTime_eval (encV := encNat) (σ := fun _ _ => false)
    (snd encCNF encCNF) (const false)
  have read : ComputableInPolyTime (fun p : ((CNF Nat × CNF Nat) × Nat) × Nat => singleton p.1.2 p.2)
      (encPair T encNat) encBool := beq (snd T encNat) (fst T encNat).snd'
  have test := CNF.computableInPolyTime_eval (σ := fun (p : (CNF Nat × CNF Nat) × Nat) => singleton p.2)
    (fst P encNat).snd' read
  exact bool_or' baseline (anyWithInput (test := fun (p : CNF Nat × CNF Nat) v => p.2.eval (singleton v))
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encCNF)) test)

private theorem finish_poly : ComputableInPolyTime finish P (encOption encBool) := by
  have empty : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.any List.isEmpty) P encBool :=
    anyWithInput (snd encCNF encCNF) ((listIsEmpty' BatchBinary.encLit).comp (snd P R))
  exact empty.ite (const (some false))
    (sparse_poly.ite (const (some true)) (ParityCatalog.attempt_poly.comp (snd encCNF encCNF)))

theorem networkAttempt_poly : ComputableInPolyTime networkAttempt encCNF (encOption encBool) :=
  finish_poly.comp (id'.prod project_poly)

def solve (f : CNF Nat) : Option Bool :=
  match networkAttempt f with
  | some b => some b
  | none => SplitRetag.combined f

theorem solve_sound {f : CNF Nat} {b : Bool} (found : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases h : networkAttempt f with
  | none => exact SplitRetag.combined_sound (by simpa [solve,h] using found)
  | some a => exact networkAttempt_sound (h.trans (by simpa [solve,h] using found))

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) networkAttempt_poly
    SplitRetag.combined_poly ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases h : networkAttempt f <;> simp [solve,h]

theorem solve_of_network {f : CNF Nat} {b : Bool} (found : networkAttempt f = some b) : solve f = some b := by
  simp [solve,found]

theorem solve_of_retag {f : CNF Nat} {b : Bool} (found : SplitRetag.combined f = some b) : solve f = some b := by
  cases h : networkAttempt f with
  | none => simpa [solve,h] using found
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((networkAttempt_sound h).trans (SplitRetag.combined_sound found).symm)
    simp [solve,h,same]

private def fork : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(100,true)],[(1,false)],[(2,false)]]

private def cycle : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(100,true),(3,true)],
  [(1,false),(3,false)],[(2,false)]]

theorem joined_control : project fork = [[(100,true)]] ∧ project cycle = [] := by decide

theorem cyclic_control : networkAttempt fork = some true ∧ networkAttempt cycle = some true ∧
    networkAttempt (fork ++ [[(100,false)]]) = some false := by decide

theorem previous_pipeline_control : SplitRetag.combined fork = none ∧ SplitRetag.combined cycle = none := by decide

end CanonicalResidual.SemanticSupport.PairComponents
