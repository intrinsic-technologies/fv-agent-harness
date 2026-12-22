import Kernel.Proofs.FamilyVectorIOParkRxBase
import Kernel.Proofs.SysTransitionParkTypedServiceRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev SegCheckX0 (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (start : PlatformState) : Check :=
  SysTransition.CodeCheck (fun _ => False) J w e sig
    (SysTransition.WithRx (SysTransition.WithRows
      (SysTransition.TameKcR C (SysTransition.NonRow SysTransition.PhysKeep0) e sig) w e sig j start))

theorem SegCheckX0.prior {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {J : Addr → UInt8 → Prop} {u j t : Nat} {x y a c : PlatformState} {o : StepObs}
    (pre : Span e sig (SegCheckX0 w e sig C J u x) u x j y)
    (hit : SegCheckX0 w e sig C J j y t a c o) : SegCheckX0 w e sig C J u x t a c o :=
  ⟨⟨hit.1.1,⟨hit.1.2.1.1,hit.1.2.1.2.prior pre⟩,hit.1.2.2⟩,hit.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem trackPlanXK0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackX w C SysTransition.PhysKeep0 (fun _ => False) J n (view b) Q) :
    Resume.PlanCost e sig (SegCheckX0 w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have path := SysTransition.followCodeXK (I := fun _ _ => True) (i := j)
    (SysTransition.ATrackX.trapCodeX (e := e) (sig := sig) cert)
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcR.pause p fun _ hp => SysTransition.PhysKeep0.nmi hp) kc
  refine (path.map (Q := SegCheckX0 w e sig C J j b) (fun _ _ _ _ _ hit =>
    SysTransition.CodeCheck.readRowsX ready.world .phys0 hit)).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stackPlanXK0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCertX n (view b) Q) :
    Resume.PlanCost e sig (SegCheckX0 w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  trackPlanXK0 he ready seg safe kc (HighCert.ATrackX.ofStack cert SysTransition.phys0_kstack)

omit [Kernel.Proofs.NetworkConfig] in
theorem copyAvoids0 {i : Fin 16} {t : Addr} {x : View} (env : Env i t x) (small : x.regs[1].toNat ≤ 16) :
    ∀ k, k < (x.regs[1] <<< 4).toNat → ¬ SysTransition.PhysKeep0 (t+64 + bump k) := by
  intro k hk keep
  have len := shiftLen small
  have := env.lo
  have := env.hi
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bk : (t+64 + bump k).toNat = t.toNat+64+k := by
    rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by omega),b64]
  have b := keep.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem copyPublicX0 {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackX w C SysTransition.PhysKeep0 (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInX hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceX
  refine run (copyRequest h env a) ?_ ?_ priv pp SysTransition.phys0_kstack ?_
    (copyAvoids0 env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Writev.copyPublicX0 {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Writev.Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, Writev.AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackX w C SysTransition.PhysKeep0 (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInX hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := Writev.copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceX
  refine run (Writev.copyRequest h env a) ?_ ?_ priv pp SysTransition.phys0_kstack ?_
    (copyAvoids0 env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

theorem readTrapPlanKX0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {a : PlatformState} {ret s : Addr} {j : Nat} {i : Fin 16}
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (SegCheckX0 w e sig C (UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  SysTransition.readTrapPlanXK0 he ready seg Ci h st ctx fs arg hret kc

end Kernel.Proofs.Direct.SlotModel.VectorIO

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.RxReplay0
open Lean Elab Command

private def phys (n : Name) : Name := `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal ++ n

private def table : List (Name × Name) :=
  [(phys `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheck, `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckX0),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheck.prior, `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckX0.prior),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanK, `Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanXK0),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.stackPlanK, `Kernel.Proofs.Direct.SlotModel.VectorIO.stackPlanXK0),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublic, `Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublicX0),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublic,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublicX0),
   (phys `Kernel.Proofs.Direct.SlotModel.SysTransition.writeTrapPlanK,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writeTrapPlanKX0),
   (phys `Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanK,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.readTrapPlanKX0),
   (`Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep, `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0),
   (`Kernel.Proofs.Direct.SlotModel.SysTransition.phys_kstack, `Kernel.Proofs.Direct.SlotModel.SysTransition.phys0_kstack),
   (`Kernel.Proofs.Direct.SlotModel.SysTransition.phys_frame_away,
     `Kernel.Proofs.Direct.SlotModel.SysTransition.phys0_frame_away),
   (`Kernel.Proofs.Direct.SlotModel.StackCopy.SCert, `Kernel.Proofs.Direct.SlotModel.StackCopy.SCertX),
   (`Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.done, `Kernel.Proofs.Direct.SlotModel.StackCopy.SCertX.done),
   (`Kernel.Proofs.Direct.SlotModel.StackCopy.Rules.bind, `Kernel.Proofs.Direct.SlotModel.StackCopy.RulesX.bind),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP.done, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.done),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP.bind, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.bind),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP.weaken,
     `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.weaken),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP.mono, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.mono),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP.atPc, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.atPc),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP.ofStack,
     `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.ofStack)]

private def target (n : Name) : Name := `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0 ++ n

private def mapConst (env : Environment) (n : Name) : Option Name :=
  match table.find? (·.1 == n) with
  | some (_,m) => if env.contains m then some m else none
  | none =>
    let pk := `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep
    let pk0 := n.replacePrefix pk `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0
    if pk.isPrefixOf n && n != pk && env.contains pk0 then some pk0 else
    let x := `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local ++ n
    let thm := match env.find? n with | some (.thmInfo _) => true | _ => false
    if thm && env.contains x then some x
    else if env.contains (target n) then some (target n) else none

private def needs (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => (mapConst env n).isSome

private partial def swap (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isApp && t.getAppFn.isConstOf `Kernel.Proofs.Direct.SlotModel.SysTransition.CodeCheck &&
        t.getAppNumArgs ≥ 7 then
      let args := t.getAppArgs.map (swap env)
      -- CodeCheck and WithRows both take the configuration first.
      let kc := args[6]!
      let rows := kc.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.WithRows 7
      let r := if rows then kc.getAppArgs[1]! else kc
      let tame := if r.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.TameKcR 4 then
        let keep := r.getAppArgs[1]!
        let base := if keep.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.NonRow 1 then keep.getAppArgs[0]! else keep
        base.isConstOf `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0
      else false
      let kc' := if tame then mkApp (mkConst `Kernel.Proofs.Direct.SlotModel.SysTransition.WithRx) kc else kc
      some (mkAppN t.getAppFn (args.set! 6 kc'))
    else match t with
      | .const n us => (mapConst env n).map fun m => .const m us
      | _ => none

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def isCert (d : TheoremVal) : Bool :=
  [`Kernel.Proofs.Direct.SlotModel.StackCopy.SCert, `Kernel.Proofs.Direct.SlotModel.Cert,
   `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackTP].any (fun s => d.type.getUsedConstants.contains s)

private partial def collect (fallback : NameSet) (n : Name) :
    StateRefT (NameSet × Array Name) CoreM Unit := do
  if (← get).1.contains n then return
  modify fun (v,c) => (v.insert n,c)
  let env ← getEnv
  if (mapConst env n).isSome then return
  match env.find? n with
  | some (.thmInfo d) =>
    if isCert d && !fallback.contains n then
      modify fun (v,c) => (v,c.push n)
      return
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then collect fallback c
  | some (.defnInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then collect fallback c
  | _ => return

private partial def visit (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if (mapConst (← getEnv) n).isSome then return
  match (← getEnv).find? n with
  | some (.thmInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then visit c
    let env ← getEnv
    unless needs env d.type || needs env d.value do return
    let name := target n
    let type := swap env d.type
    let value := swap env d.value
    logInfo m!"RX replay of {n}"
    addDecl (.thmDecl { name, type, value, levelParams := d.levelParams })
  | some (.defnInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then visit c
  | _ => return

elab "vecx0_read " id:ident : command => do
  let n := id.getId
  let mut fallback : NameSet := {}
  for _ in [0:64] do
    let (_,(_,certs)) ← liftCoreM ((collect fallback n).run ({},#[]))
    if certs.isEmpty then break
    for c in certs do
      let rel := c.replacePrefix `Kernel.Proofs.Direct Name.anonymous
      let saved := (← get).messages
      elabCommand (← `(command| tamex_read $(mkIdent rel)))
      if (← getEnv).contains (`Kernel.Proofs.Direct.SlotModel.StackCopyX.Local ++ c) then
        logInfo m!"tamex_read {rel}"
      else
        modify fun st => { st with messages := saved }
        fallback := fallback.insert c
  discard <| liftCoreM ((visit n).run {})
  unless (← getEnv).contains (target n) do
    throwError "No RX form produced for {n}"

end Kernel.Proofs.Direct.SlotModel.VectorIO.RxReplay0
