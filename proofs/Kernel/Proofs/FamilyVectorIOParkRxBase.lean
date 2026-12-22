import Kernel.Proofs.FamilyVectorIOParkPhysBase
import Kernel.Proofs.NicAdminMacTrapXK
import Kernel.Proofs.NicAdminMacBaseRxCheck
import Kernel.Proofs.SlotCopyRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev SegCheckX (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (start : PlatformState) : Check :=
  SysTransition.CodeCheck (fun _ => False) J w e sig
    (SysTransition.WithRx (SysTransition.WithRows
      (SysTransition.TameKcR C (SysTransition.NonRow SysTransition.PhysKeep) e sig) w e sig j start))

theorem SegCheckX.prior {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {J : Addr → UInt8 → Prop} {u j t : Nat} {x y a c : PlatformState} {o : StepObs}
    (pre : Span e sig (SegCheckX w e sig C J u x) u x j y)
    (hit : SegCheckX w e sig C J j y t a c o) : SegCheckX w e sig C J u x t a c o :=
  ⟨⟨hit.1.1,⟨hit.1.2.1.1,hit.1.2.1.2.prior pre⟩,hit.1.2.2⟩,hit.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem trackPlanXK {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackX w C SysTransition.PhysKeep (fun _ => False) J n (view b) Q) :
    Resume.PlanCost e sig (SegCheckX w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have path := SysTransition.followCodeXK (I := fun _ _ => True) (i := j)
    (SysTransition.ATrackX.trapCodeX (e := e) (sig := sig) cert)
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcR.pause p fun _ hp => SysTransition.PhysKeep.nmi hp) kc
  refine (path.map (Q := SegCheckX w e sig C J j b) (fun _ _ _ _ _ hit =>
    SysTransition.CodeCheck.readRowsX ready.world .phys hit)).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stackPlanXK {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCertX n (view b) Q) :
    Resume.PlanCost e sig (SegCheckX w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  trackPlanXK he ready seg safe kc (HighCert.ATrackX.ofStack cert SysTransition.phys_kstack)

omit [Kernel.Proofs.NetworkConfig] in
theorem dropWorkspaceX {w : InitialWorld} {C : Prop} {J : Addr → UInt8 → Prop} {n : Nat}
    {Q : View → Prop} {K D : Addr → Prop} {y : View}
    (h : HighCert.ATrackX w C K D (fun a v => Workspace a ∨ J a v) n y Q) :
    HighCert.ATrackX w C K D J n y Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tame _ ih => exact .issue site ip g st tame ih
  | memory site pub priv ip g jr st tame _ ih =>
    exact .memory site pub priv ip g (fun s p v mem nw => (jr s p v mem nw).resolve_left nw)
      st tame ih

omit [Kernel.Proofs.NetworkConfig] in
theorem copyPublicX {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackX w C SysTransition.PhysKeep (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInX hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceX
  refine run (copyRequest h env a) ?_ ?_ priv pp SysTransition.phys_kstack ?_
    (SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyAvoids env small)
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
theorem Writev.copyPublicX {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Writev.Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, Writev.AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackX w C SysTransition.PhysKeep (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInX hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := Writev.copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceX
  refine run (Writev.copyRequest h env a) ?_ ?_ priv pp SysTransition.phys_kstack ?_
    (SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.copyAvoids env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

theorem Writev.writeTrapPlanKX {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop}
    (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view b))
    (_calls : SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C (view b) i s ret)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (SegCheckX w e sig C (HighCopy.PoolLog w) k b) n k b
      (fun _ c => HighCert.TrapResult (fun _ => False) w e b
          (DwordCompare.Write.RawPost w (view b) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  SysTransition.writeTrapPlanXK (C := C) (j := k) he hw Ci src ready seg kc

end Kernel.Proofs.Direct.SlotModel.VectorIO

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.RxReplay
open Lean Elab Command

private def phys (n : Name) : Name := `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal ++ n

private def table : List (Name × Name) :=
  [(phys `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheck, `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckX),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheck.prior, `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckX.prior),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanK, `Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanXK),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.stackPlanK, `Kernel.Proofs.Direct.SlotModel.VectorIO.stackPlanXK),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublic, `Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublicX),
   (phys `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublic,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublicX),
   (phys `Kernel.Proofs.Direct.SlotModel.SysTransition.writeTrapPlanK,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writeTrapPlanKX),
   (phys `Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanK,
     `Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanXK),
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

private def target (n : Name) : Name := `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal ++ n

private def mapConst (env : Environment) (n : Name) : Option Name :=
  match table.find? (·.1 == n) with
  | some (_,m) => if env.contains m then some m else none
  | none =>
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
        base.isConstOf `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep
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

elab "vecx_read " id:ident : command => do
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

end Kernel.Proofs.Direct.SlotModel.VectorIO.RxReplay
