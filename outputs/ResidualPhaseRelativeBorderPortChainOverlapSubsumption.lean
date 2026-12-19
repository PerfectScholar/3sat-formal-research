import ResidualPhaseRelativeBorderPortChainOverlapNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

structure Aligned (c : Constraint Table Nat) : Prop where
  formed : c.rel.wellFormed=true
  arity : c.rel.arity=c.scope.length
  unique : c.scope.Nodup

def AlignedTables (f : Tables) : Prop := ∀ c∈f, Aligned c

theorem below_aligned {g f : Tables} (sub : MixedClosure.Below g f) (valid : AlignedTables f) :
    AlignedTables g := by
  intro c hc
  obtain ⟨d,hd,h⟩ := MixedClosure.below_origin sub hc
  exact ⟨MixedClosure.below_formed sub (fun t ht => (valid t ht).formed) c hc,
    h.arity.trans ((valid d hd).arity.trans (congrArg List.length h.scope.symm)),
    h.scope.symm ▸ (valid d hd).unique⟩

private theorem read_map (c : Constraint Table Nat) (a : Nat → Bool) {v : Nat} (hv : v∈c.scope) :
    Overlap.read c (c.scope.map a) v = a v := by
  simpa only [Overlap.read,nameFormula_vars] using
    SAT.assignment_vars_map (nameFormula c.scope) a (by simpa only [nameFormula_vars] using hv)

private theorem coordinate (c : Constraint Table Nat) {v : Nat} (hv : v∈c.scope) :
    (v,c.scope.idxOf v)∈c.scope.zipIdx :=
  List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr
    ⟨List.idxOf_lt_length_of_mem hv,List.getElem_idxOf _⟩)

private theorem pair_support {f : Tables} {d : Constraint Table Nat} (used : d∈f)
    {a : Nat → Bool} (model : (ProjectedPins.shadow f).eval a=true)
    {x y : Nat} (hx : x∈d.scope) (hy : y∈d.scope) :
    ∃ z∈d.rel.rows, Overlap.read d z x=a x ∧ Overlap.read d z y=a y := by
  have all := BinaryExact.shadow_compatible model used
  have yes := List.all_eq_true.mp (List.all_eq_true.mp all _ (coordinate d hx)) _ (coordinate d hy)
  have xBit := read_map d a hx
  have yBit := read_map d a hy
  simp only [Overlap.read,SAT.assignment,nameFormula_vars] at xBit yBit
  have seen : ProjectedPins.seen d (x,d.scope.idxOf x) (y,d.scope.idxOf y) (a x,a y)=true := by
    simpa only [BinaryExact.pairSeen,Prod.snd,xBit,yBit] using yes
  obtain ⟨z,hz,values⟩ := List.any_eq_true.mp seen
  exact ⟨z,hz,by simpa only [Bool.and_eq_true,beq_iff_eq,Overlap.read,SAT.assignment,nameFormula_vars] using values⟩

private theorem shared_short {c d : Constraint Table Nat}
    (width : d.scope.length≤3) (outside : ¬d.scope ⊆ c.scope) :
    (d.scope.filter c.scope.contains).length≤2 := by
  have missed : ∃ v∈d.scope, v∉c.scope := by
    by_contra absent
    exact outside (fun v hv => by by_contra h; exact absent ⟨v,hv,h⟩)
  obtain ⟨v,hv,absent⟩ := missed
  have shorter : (d.scope.filter c.scope.contains).length<d.scope.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨v,hv,by simpa using absent⟩
  omega

theorem supported_by_shadow {f : Tables} {c d : Constraint Table Nat} {w : List Bool}
    (used : d∈f) (width : d.scope.length≤3) (nonempty : d.rel.rows≠[])
    (outside : ¬d.scope ⊆ c.scope) {a : Nat → Bool}
    (model : (ProjectedPins.shadow f).eval a=true)
    (pins : ∀ v∈c.scope, a v=Overlap.read c w v) :
    Overlap.supported c w d=true := by
  let shared := d.scope.filter c.scope.contains
  have short : shared.length≤2 := shared_short width outside
  have inside : shared ⊆ d.scope := fun _ hv => (List.mem_filter.mp hv).1
  have choose : ∃ z∈d.rel.rows, ∀ v∈shared, Overlap.read d z v=a v := by
    rcases eq : shared with _ | ⟨x,_ | ⟨y,rest⟩⟩
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨z,hz,by simp⟩
    · have hx : x∈d.scope := inside (by simp [eq])
      obtain ⟨z,hz,h,_⟩ := pair_support used model hx hx
      exact ⟨z,hz,by simpa [eq] using h⟩
    · have nil : rest=[] := by simpa [eq] using short
      subst rest
      have hx : x∈d.scope := inside (by simp [eq])
      have hy : y∈d.scope := inside (by simp [eq])
      obtain ⟨z,hz,hx',hy'⟩ := pair_support used model hx hy
      exact ⟨z,hz,by simpa [eq] using And.intro hx' hy'⟩
  obtain ⟨z,hz,same⟩ := choose
  refine List.any_eq_true.mpr ⟨z,hz,Overlap.agree_iff.mpr ?_⟩
  intro v hd hc
  exact (pins v hc).symm.trans (same v (List.mem_filter.mpr ⟨hd,List.contains_iff_mem.mpr hc⟩)).symm

theorem supported_covered {c d : Constraint Table Nat} (w : List Bool)
    (valid : Aligned d) (inside : d.scope ⊆ c.scope) :
    Overlap.supported c w d=ScopeConjunction.check c w d := by
  rw [ScopeConjunction.check_scope c d w inside]
  let a := Overlap.read c w
  have answer : Overlap.supported c w d=true ↔ d.eval Table.sem a=true := by
    constructor
    · intro h
      obtain ⟨z,hz,same⟩ := List.any_eq_true.mp h
      have words := BlindTriples.read_word valid.unique
        ((Table.wellFormed_eq_true.mp valid.formed z hz).trans valid.arity)
      have map_eq : d.scope.map a=d.scope.map (Overlap.read d z) :=
        List.map_congr_left (fun v hv => Overlap.agree_iff.mp same v hv (inside hv))
      exact Table.sem_eq_true.mpr ⟨valid.formed,(map_eq.trans words).symm ▸ hz⟩
    · intro h
      refine List.any_eq_true.mpr ⟨d.scope.map a,(Table.sem_eq_true.mp h).2,Overlap.agree_iff.mpr ?_⟩
      exact fun v hv _ => (read_map d a hv).symm
  exact Bool.eq_iff_iff.mpr answer

private theorem zip_projection (ns : List Nat) (a : Nat → Bool) :
    ns.zip (ns.map a)=ns.map (fun v => (v,a v)) := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem read_pins {c : Constraint Table Nat} {w : List Bool} (valid : Aligned c)
    (row : w∈c.rel.rows) {a : Nat → Bool} (pins : ∀ l∈c.scope.zip w, a l.1=l.2) :
    ∀ v∈c.scope, a v=Overlap.read c w v := by
  have reconstruct := BlindTriples.read_word valid.unique
    ((Table.wellFormed_eq_true.mp valid.formed w row).trans valid.arity)
  have zip : c.scope.zip w=c.scope.map (fun v => (v,Overlap.read c w v)) :=
    (congrArg (List.zip c.scope) reconstruct.symm).trans (zip_projection ..)
  intro v hv
  exact pins (v,Overlap.read c w v) (zip ▸ List.mem_map_of_mem hv)

theorem check_eq_on_viable {f : Tables} {c d : Constraint Table Nat} {w : List Bool}
    (source : Aligned c) (target : Aligned d) (row : w∈c.rel.rows)
    (used : d∈f) (width : d.scope.length≤3) (nonempty : d.rel.rows≠[])
    (viable : BinaryInterface.trimRow (ProjectedPins.shadow f) c w=true) :
    Overlap.supported c w d=ScopeConjunction.check c w d := by
  by_cases inside : d.scope ⊆ c.scope
  · exact supported_covered w target inside
  · obtain ⟨a,model,pins⟩ := (ProjectedPins.viable_exact (ProjectedPins.shadow_binary f) _).mp viable
    have cover : d.scope.all c.scope.contains≠true := fun h =>
      inside (fun _ hv => List.contains_iff_mem.mp (List.all_eq_true.mp h _ hv))
    simp only [ScopeConjunction.check,cover]
    exact supported_by_shadow used width nonempty inside model (read_pins source row pins)

private theorem each_has_rows {f : Tables} (live : hasEmpty f=false) {d : Constraint Table Nat} (hd : d∈f) :
    d.rel.rows≠[] := by
  intro nil
  have hit : hasEmpty f=true := List.any_eq_true.mpr ⟨d,hd,by simp [nil]⟩
  simp [live] at hit

private theorem fixed_rows_viable {f : Tables} (fixed : MixedClosure.byBinary f=f)
    {c : Constraint Table Nat} (used : c∈f) {w : List Bool} (row : w∈c.rel.rows) :
    BinaryInterface.trimRow (ProjectedPins.shadow f) c w=true := by
  have tables : f.map (BinaryInterface.trimTable (ProjectedPins.shadow f))=f.map id := by
    simpa only [List.map_id,MixedClosure.byBinary,BinaryInterface.trim] using fixed
  have thisRow := List.map_inj_left.mp tables c used
  have kept : w∈(BinaryInterface.trimTable (ProjectedPins.shadow f) c).rel.rows :=
    thisRow.symm ▸ row
  exact (List.mem_filter.mp kept).2

theorem refine_eq_of_binary_fixed {f : Tables} (formed : AlignedTables f)
    (width : ∀ c∈f, c.scope.length≤3) (live : hasEmpty f=false) (fixed : MixedClosure.byBinary f=f) :
    Overlap.refine f=ScopeConjunction.refineTables f := by
  apply List.map_congr_left
  intro c hc
  unfold Overlap.refineTable ScopeConjunction.refineTable ScopeConjunction.stays
  congr 2
  apply List.filter_congr
  intro w hw
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall₂_congr
  intro d hd
  rw [check_eq_on_viable (formed c hc) (formed d hd) hw hd (width d hd) (each_has_rows live hd)
    (fixed_rows_viable fixed hc hw)]

private theorem filter_le {A : Type} {xs ys : List A} (sub : xs.Sublist ys) {p q : A → Bool}
    (keep : ∀ w∈xs, p w=true → q w=true) : (xs.filter p).Sublist (ys.filter q) := by
  have stable : (xs.filter p).filter q=xs.filter p := List.filter_eq_self.mpr fun w hw =>
    keep w (List.mem_filter.mp hw).1 (List.mem_filter.mp hw).2
  rw [← stable]
  exact (List.filter_sublist.trans sub).filter q

theorem overlap_le_scope {f : Tables} (formed : AlignedTables f) :
    MixedClosure.Below (Overlap.refine f) (ScopeConjunction.refineTables f) := by
  have all (cs : Tables) : MixedClosure.Below (cs.map (Overlap.refineTable f))
      (cs.map (ScopeConjunction.refineTable f)) := by
    induction cs with
    | nil => exact List.Forall₂.nil
    | cons c cs ih =>
      refine List.Forall₂.cons ⟨rfl,rfl,filter_le (List.Sublist.refl _) ?_⟩ ih
      intro w _ support
      apply List.all_eq_true.mpr
      intro d rd
      by_cases cover : d.scope ⊆ c.scope
      · rw [← supported_covered w (formed d rd) cover]
        exact List.all_eq_true.mp support d rd
      · have notAll : d.scope.all c.scope.contains≠true := fun h =>
          cover (fun _ hv => List.contains_iff_mem.mp (List.all_eq_true.mp h _ hv))
        simp [ScopeConjunction.check,notAll]
  exact all f

theorem overlap_mono {g f : Tables} (sub : MixedClosure.Below g f) :
    MixedClosure.Below (Overlap.refine g) (Overlap.refine f) := by
  have findTarget (gs fs : Tables) (related : MixedClosure.Below gs fs)
      (d : Constraint Table Nat) (used : d∈fs) : ∃ e∈gs, MixedClosure.FewerRows e d := by
    induction related with
    | nil => simp at used
    | @cons e first es ds h _ ih =>
      rcases List.mem_cons.mp used with rfl | later
      · exact ⟨e,List.mem_cons_self,h⟩
      · obtain ⟨t,ht,smaller⟩ := ih later
        exact ⟨t,List.mem_cons_of_mem e ht,smaller⟩
  have map (gs fs : Tables) (related : MixedClosure.Below gs fs) :
      MixedClosure.Below (gs.map (Overlap.refineTable g)) (fs.map (Overlap.refineTable f)) := by
    induction related with
    | nil => exact List.Forall₂.nil
    | @cons c c' gs fs here _ ih =>
      refine List.Forall₂.cons ⟨here.scope,here.arity,filter_le here.rows ?_⟩ ih
      intro w _ support
      apply List.all_eq_true.mpr
      intro d hd
      obtain ⟨e,he,h⟩ := findTarget g f sub d hd
      obtain ⟨z,hz,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp support e he)
      refine List.any_eq_true.mpr ⟨z,h.rows.subset hz,?_⟩
      simpa only [Overlap.agree,Overlap.read,here.scope,h.scope] using yes
  exact map g f sub

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.OverlapSubsumption
