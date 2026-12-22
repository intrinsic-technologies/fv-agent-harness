import Kernel.Proofs.FamilyVectorIOParkServiceRxBase
import Kernel.Proofs.NicAdminMacCopySRead
import Kernel.Proofs.NicAdminMacTrapSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev SegCheckS0 (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (start : PlatformState) : Check :=
  SysTransition.CodeCheck (fun _ => False) J w e sig
    (SysTransition.WithRx (SysTransition.WithRows
      (SysTransition.TameKcS C (SysTransition.NonRow SysTransition.PhysKeep0) (fun _ => False) J w e sig) w e sig j start))

theorem SegCheckS0.prior {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {J : Addr → UInt8 → Prop} {u j t : Nat} {x y a c : PlatformState} {o : StepObs}
    (pre : Span e sig (SegCheckS0 w e sig C J u x) u x j y)
    (hit : SegCheckS0 w e sig C J j y t a c o) : SegCheckS0 w e sig C J u x t a c o :=
  ⟨⟨hit.1.1,⟨hit.1.2.1.1,hit.1.2.1.2.prior pre⟩,hit.1.2.2⟩,hit.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem trackPlanSK0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackS w C SysTransition.PhysKeep0 (fun _ => False) J n (view b) Q) :
    Resume.PlanCost e sig (SegCheckS0 w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have path := SysTransition.followCodeXK (I := fun _ _ => True) (i := j)
    (SysTransition.ATrackS.trapCodeS (e := e) (sig := sig) cert)
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => SysTransition.PhysKeep0.nmi hp) kc
  refine (path.map (Q := SegCheckS0 w e sig C J j b) (fun _ _ _ _ _ hit =>
    SysTransition.CodeCheck.readRows ready.world .phys0 hit)).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stackPlanSK0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) (cert : StackCopy.SCertX n (view b) Q) :
    Resume.PlanCost e sig (SegCheckS0 w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  trackPlanSK0 he ready seg safe kc (HighCert.ATrackS.ofStack cert SysTransition.phys0_kstack)

omit [Kernel.Proofs.NetworkConfig] in
theorem dropWorkspaceS {w : InitialWorld} {C : Prop} {J : Addr → UInt8 → Prop} {n : Nat}
    {Q : View → Prop} {K D : Addr → Prop} {y : View}
    (h : HighCert.ATrackS w C K D (fun a v => Workspace a ∨ J a v) n y Q) :
    HighCert.ATrackS w C K D J n y Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tame _ ih => exact .issue site ip g st tame ih
  | memory site pub loc off ip g jr st tame _ ih =>
    exact .memory site pub loc off ip g (fun s p v mem nw => (jr s p v mem nw).resolve_left nw)
      st tame ih

omit [Kernel.Proofs.NetworkConfig] in
theorem notServiceLow {q : Addr} (hq : q.toNat < 2^32) : ¬ HighCert.ServicePage.contains q := by
  have : 2^32 ≤ HighCert.ServicePage.base.toNat := by decide +kernel
  unfold PhysRange.contains
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem copyPublicS0 {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ HighCert.ServicePage.contains (t+64 + bump k)) →
      HighCert.ATrackS w C SysTransition.PhysKeep0 (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInX hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceS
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
theorem Writev.copyPublicS0 {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Writev.Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, Writev.AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ HighCert.ServicePage.contains (t+64 + bump k)) →
      HighCert.ATrackS w C SysTransition.PhysKeep0 (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y) := by
  obtain ⟨n,run⟩ := StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInX hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := Writev.copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceS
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

end Kernel.Proofs.Direct.SlotModel.VectorIO

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.RxReplayS0
open Lean Elab Command

private def table : List (Name × Name) :=
  [(`Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckX0, `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckS0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckX0.prior, `Kernel.Proofs.Direct.SlotModel.VectorIO.SegCheckS0.prior),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanXK0, `Kernel.Proofs.Direct.SlotModel.VectorIO.trackPlanSK0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.stackPlanXK0, `Kernel.Proofs.Direct.SlotModel.VectorIO.stackPlanSK0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublicX0, `Kernel.Proofs.Direct.SlotModel.VectorIO.copyPublicS0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublicX0,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyPublicS0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.readTrapPlanKX0, `Kernel.Proofs.Direct.SlotModel.VectorIO.readTrapPlanKS0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writeTrapPlanKX0,
     `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writeTrapPlanKS0),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.notPrivate, `Kernel.Proofs.Direct.SlotModel.VectorIO.notServiceLow),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.notPrivate, `Kernel.Proofs.Direct.SlotModel.VectorIO.notServiceLow),
   (`Kernel.Spec.PageTable.privatePage, `Kernel.Proofs.Direct.SlotModel.HighCert.ServicePage),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.done, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.done),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.bind, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.bind),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.weaken, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.weaken),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.mono, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.mono),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.atPc, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.atPc),
   (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.ofStack, `Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.ofStack)]

private def target (n : Name) : Name := `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0 ++ n

private def mapConst (env : Environment) (n : Name) : Option Name :=
  match table.find? (·.1 == n) with
  | some (_,m) => if env.contains m then some m else none
  | none => if env.contains (target n) then some (target n) else none

private def needs (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => (mapConst env n).isSome

private partial def swap (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isApp && t.getAppFn.isConstOf `Kernel.Proofs.Direct.SlotModel.SysTransition.CodeCheck &&
        t.getAppNumArgs ≥ 7 then
      let args := t.getAppArgs.map (swap env)
      -- CodeCheck and WithRows both take the configuration first.
      let kc := args[6]!
      let kc' :=
        if kc.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.WithRx 1 then
          let inner := kc.getAppArgs[0]!
          let rows := inner.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.WithRows 7
          let r := if rows then inner.getAppArgs[1]! else inner
          let promote := if r.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.TameKcR 4 then
            let keep := r.getAppArgs[1]!
            let base := if keep.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.NonRow 1 then keep.getAppArgs[0]! else keep
            base.isConstOf `Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep0
          else false
          if promote then
            let ra := r.getAppArgs
            let slot := mkAppN (mkConst `Kernel.Proofs.Direct.SlotModel.SysTransition.TameKcS)
              #[args[0]!, ra[0]!, ra[1]!, args[1]!, args[2]!, args[3]!, ra[2]!, ra[3]!]
            let both := if rows then mkAppN inner.getAppFn (inner.getAppArgs.set! 1 slot) else slot
            mkApp (mkConst `Kernel.Proofs.Direct.SlotModel.SysTransition.WithRx) both
          else kc
        else kc
      some (mkAppN t.getAppFn (args.set! 6 kc'))
    else match t with
      | .const n us => (mapConst env n).map fun m => .const m us
      | _ => none

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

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

elab "vecxs0_read " id:ident : command => do
  let n := id.getId
  discard <| liftCoreM ((visit n).run {})
  unless (← getEnv).contains (target n) do
    throwError "No slot-independent form produced for {n}"

end Kernel.Proofs.Direct.SlotModel.VectorIO.RxReplayS0
