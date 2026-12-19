import ResidualPhaseRelativeBorderPortChainBinaryInterface

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryInterface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open ProjectedPins (shadow shadow_binary shadow_sound viable_exact)

attribute [local irreducible] exterior

private def nae : Constraint Table Nat :=
  ⟨⟨3,[[false,false,true],[false,true,false],[false,true,true],
    [true,false,false],[true,false,true],[true,true,false]]⟩,[0,1,2]⟩

private def equal : Constraint Table Nat := ⟨⟨2,[[false,false],[true,true]]⟩,[0,99]⟩

private def zero (v : Nat) : Constraint Table Nat := ⟨⟨1,[[false]]⟩,[v]⟩

def mixed : Tables := [nae,equal,zero 99]

def forced : Tables := [nae,equal,zero 99,zero 99,zero 99,zero 1,zero 2]

private theorem hard_mixed : hard mixed=[nae] := by decide

private theorem hard_forced : hard forced=[nae] := by decide

theorem mixed_interface : interface mixed=[0,1,2] := by rw [interface,hard_mixed]; decide

private theorem forced_interface : interface forced=[0,1,2] := by rw [interface,hard_forced]; decide

theorem private_name_removed : 99∉(boundary mixed).vars := by
  intro used
  have carried := boundary_names mixed used
  rw [mixed_interface] at carried
  exact (show 99∉([0,1,2] : List Nat) by decide) carried

private theorem checkExact {f : Tables} {a : Nat → Bool} (model : (shadow f).eval a=true)
    {c : Constraint Table Nat} (used : c∈f) (width : c.scope.length≤3)
    (exactTable : BinaryExact.exactTable c=true) : c.eval Table.sem a=true :=
  (BinaryExact.exactTable_iff width).mp exactTable _ (List.length_map _)
    (BinaryExact.shadow_compatible model used)

private theorem zero_value {f : Tables} {a : Nat → Bool} {v : Nat}
    (model : (shadow f).eval a=true) (used : zero v∈f) : a v=false := by
  have ht := checkExact model used (show (zero v).scope.length≤3 from by simp [zero]) (by rfl)
  have member := (Table.sem_eq_true.mp ht).2
  simpa [zero,Constraint.eval] using member

private theorem zero_boundary {f : Tables} {a : Nat → Bool} (model : (boundary f).eval a=true)
    (name : 0∈interface f) (edge : equal∈f) (pin : zero 99∈f) : a 0=false := by
  obtain ⟨b,fit,agrees⟩ := (exterior_exact (shadow_binary f) (interface f) a).mp model
  have source := zero_value fit pin
  have copied := checkExact fit edge (by decide) (by decide)
  have member := (Table.sem_eq_true.mp copied).2
  change [b 0,b 99]∈[[false,false],[true,true]] at member
  have hb : b 0=false := by simpa [source] using member
  exact (agrees 0 name).symm.trans hb

private def assignment (y z : Bool) (v : Nat) : Bool := if v=1 then y else if v=2 then z else false

private theorem mixed_model {y z : Bool} (legal : nae.rel.sem [false,y,z]=true) :
    mixed.eval Table.sem (assignment y z)=true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [mixed,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact legal
  · rfl
  · rfl

private theorem keep_mixed (x y z : Bool) (legal : nae.rel.sem [x,y,z]=true) :
    trimRow (boundary mixed) nae [x,y,z]= !x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro kept
    obtain ⟨a,model,pins⟩ :=
      (viable_exact (q := boundary mixed) (prepare_binary mixed) (nae.scope.zip [x,y,z])).mp kept
    have bit : a 0=x := pins (0,x) (by simp [nae])
    have inferred := zero_boundary (f := mixed) model (by rw [mixed_interface]; simp) (by decide) (by decide)
    rw [inferred] at bit
    simp [← bit]
  · intro off
    have hx : x=false := by cases x <;> simp_all
    subst x
    have before := shadow_sound (mixed_model legal)
    have projected := (exterior_exact (shadow_binary mixed) (interface mixed) (assignment y z)).mpr
      ⟨_,before,fun _ _ => rfl⟩
    apply (viable_exact (q := boundary mixed) (prepare_binary mixed) (nae.scope.zip [false,y,z])).mpr
    refine ⟨_,projected,?_⟩
    intro l used
    change l∈[(0,false),(1,y),(2,z)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> rfl

private def reduced : Constraint Table Nat :=
  ⟨⟨3,[[false,false,true],[false,true,false],[false,true,true]]⟩,[0,1,2]⟩

theorem mixed_trimmed : (prepare mixed).2=[reduced] := by
  change (hard mixed).map (trimTable (boundary mixed))=[reduced]
  rw [hard_mixed]
  apply congrArg (fun c : Constraint Table Nat => [c])
  have filterEq : nae.rel.rows.filter (trimRow (boundary mixed) nae)=
      nae.rel.rows.filter (fun w => !w.headD false) := by
    apply List.filter_congr
    intro w used
    simp only [nae,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact keep_mixed _ _ _ (by decide)
  change (⟨⟨3,nae.rel.rows.filter (trimRow (boundary mixed) nae)⟩,[0,1,2]⟩ : Constraint Table Nat)=reduced
  rw [filterEq]
  rfl

theorem mixed_old_direct_declines : BinaryExact.direct mixed=none := by
  have sat := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨shadow_binary mixed,assignment false true,shadow_sound (mixed_model (by decide))⟩
  have nonempty : hasEmpty mixed=false := by decide
  have failed : BinaryExact.ready mixed=false := by decide
  simp [BinaryExact.direct,sat,nonempty,failed]

theorem mixed_direct_accepts : direct mixed=some true := by
  have fit : BinaryExact.ready (prepare mixed).2=true := by rw [mixed_trimmed]; decide
  obtain ⟨b,hit⟩ := screen_ready fit
  have shape : ∀ c∈mixed, c.scope.length≤3 ∧ c.rel.wellFormed=true := by
    intro c hc
    simp only [mixed,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  change direct mixed=some b at hit
  have yes := (direct_sound (fun c hc => (shape c hc).1) (fun c hc => (shape c hc).2) hit).mpr
    ⟨_,mixed_model (y := false) (z := true) (by decide)⟩
  rwa [yes] at hit

private theorem forced_all_zero {a : Nat → Bool} (model : (boundary forced).eval a=true)
    {v : Nat} (name : v∈[0,1,2]) : a v=false := by
  have keep0 := zero_boundary model (by rw [forced_interface]; simp) (by decide) (by decide)
  obtain ⟨b,fit,agrees⟩ := (exterior_exact (shadow_binary forced) (interface forced) a).mp model
  simp only [List.mem_cons,List.not_mem_nil,or_false] at name
  rcases name with rfl | rfl | rfl
  · exact keep0
  · exact (agrees 1 (by rw [forced_interface]; simp)).symm.trans (zero_value fit (by decide))
  · exact (agrees 2 (by rw [forced_interface]; simp)).symm.trans (zero_value fit (by decide))

theorem forced_rows_empty : hasEmpty (prepare forced).2=true := by
  have nowhere : (trimTable (boundary forced) nae).rel.rows=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro w used kept
    obtain ⟨a,model,pins⟩ :=
      (viable_exact (q := boundary forced) (prepare_binary forced) (nae.scope.zip w)).mp kept
    have nonzero : ∃ v∈[0,1,2], (v,true)∈nae.scope.zip w := by
      simp only [nae,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨v,hv,picked⟩ := nonzero
    exact Bool.false_ne_true ((forced_all_zero model hv).symm.trans (pins (v,true) picked))
  change hasEmpty ((hard forced).map (trimTable (boundary forced)))=true
  rw [hard_forced]
  simp [hasEmpty,nowhere]

theorem forced_prior_unanswered : BinaryExact.decideTables forced=none := by
  have sat : TwoSAT.solve (shadow forced)=true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨shadow_binary forced,fun _ => false,by decide⟩
  have inhabited : hasEmpty forced=false := by decide
  have failed : BinaryExact.ready forced=false := by decide
  have cap : capCheck (ParityLift.lift forced)=false := by decide
  simp [BinaryExact.decideTables,BinaryExact.direct,BinaryExact.fallback,sat,inhabited,failed,cap]

theorem forced_direct_rejects : direct forced=some false := by
  simp [direct,screen,forced_rows_empty]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryInterface
