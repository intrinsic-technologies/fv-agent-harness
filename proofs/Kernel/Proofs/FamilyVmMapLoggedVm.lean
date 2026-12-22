import Kernel.Proofs.FamilyVmMapLoggedPlan
import Kernel.Proofs.RunServiceCleanupLogged
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.HighCertSession

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (frameBase dir idx)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base : PlatformState} {s : Fin 16} {va : Addr}
  {t : Nat} {a d : PlatformState} {o : StepObs} {P : Addr → Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem frameHigh (s : Fin 16) (va : Addr) :
    (frameBase s va).toNat = (c6iMetalLayout.slotBase s).toNat +
      ((dir va).val * 512 + (idx va).val) * 4096 ∧
    2^32 ≤ (c6iMetalLayout.slotBase s).toNat ∧ (c6iMetalLayout.slotBase s).toNat ≤ 2^38 := by
  have hs := (show ∀ j : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase j).toNat ∧
    (c6iMetalLayout.slotBase j).toNat ≤ 2^38 from by decide) s
  have dl := (dir va).isLt
  have il := (idx va).isLt
  refine ⟨?_,hs⟩
  unfold frameBase SlotMap.base4K
  exact addr_sum _ _ (by omega)

theorem mapStoresAvoid (chk : MapLog w e sig s va t a d o)
    (ws : ∀ p, P p → ¬ SlotModel.Workspace p)
    (nmi : ∀ p, P p → ¬ NmiFrameBytes awsInterruptProfile p)
    (low : ∀ p, P p → p.toNat < 2^32) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ P p := by
  intro q v mem hq
  obtain ⟨i,hi,eq,_⟩ := chk.1.1.trace.journal mem (ws q hq) (nmi q hq)
  obtain ⟨fb,lo,top⟩ := frameHigh s va
  have dl := (dir va).isLt
  have il := (idx va).isLt
  have e1 := congrArg BitVec.toNat eq
  have e2 : (frameBase s va + bump i).toNat = (frameBase s va).toNat + i :=
    addr_sum _ _ (by omega)
  have := low q hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem nicLow (hw : valid w) {p : Addr} (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : p.toNat < 2^32 := by
  unfold NicMemory at hp
  rw [nic_addr hw] at hp
  change DeviceSafe p at hp
  unfold DeviceSafe at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem configNic (hw : valid w) {p : Addr} (hp : NicBar.ConfigBytes p) : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change DeviceSafe p
  unfold DeviceSafe
  unfold NicBar.ConfigBytes Window at hp
  omega

theorem mapStoresOffNic (hw : valid w) (chk : MapLog w e sig s va t a d o) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  mapStoresAvoid chk (fun _ hp => SlotModel.Workspace.device hw hp)
    (fun _ hp nmi => InterruptFrame.off_nic hw nmi hp) (fun _ hp => nicLow hw hp)

theorem mapStoresOffLayout (chk : MapLog w e sig s va t a d o) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ DwordCompare.Write.layoutByte p :=
  mapStoresAvoid chk
    (fun _ hp ws => by
      have := ws.bounds
      unfold DwordCompare.Write.layoutByte Direct.UserMap.layoutArea Window at hp
      omega)
    (fun _ hp nmi => by
      rw [InterruptFrame.inside] at nmi
      unfold DwordCompare.Write.layoutByte Direct.UserMap.layoutArea Window at hp
      omega)
    (fun _ hp => by
      unfold DwordCompare.Write.layoutByte Direct.UserMap.layoutArea Window at hp
      omega)

theorem traceFrame (tr : HighCert.KernelTrace D J w e sig t a d o)
    (stores : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ P p)
    (stable : ∀ p, P p → Resume.StableByte w p) : Frame P a.cpu.external d.cpu.external := by
  cases tr with
  | issue step =>
    obtain ⟨_,issued,svc⟩ := step.bus
    have fr := svc.frame
    rw [issued.ram,(raised_fields (sig t) a).2.2.2.2.1] at fr
    refine (SysTransition.journalFrame _ fun p v jm => stores p v ?_).trans
      (fr.mono fun p hp => (stable p hp).2)
    rw [issued.log]
    exact jm
  | pause p => exact p.slot.stable.mono fun q hq => stable q hq

theorem MapTameTick.roles (hw : valid w) (chk : MapTameTick w e sig base s va t a d o) :
    Frame Registry.roleBytes a.cpu.external d.cpu.external :=
  traceFrame chk.1.1.1 (fun p v mem hp => chk.1.1.2.1.2 p v mem (.inl (.inl hp)))
    (fun _ hp => by
      first
        | exact Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp))
        | exact Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp))
        | exact SlotModel.Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp)))

theorem MapTameTick.files (hw : valid w) (chk : MapTameTick w e sig base s va t a d o) :
    Frame Registry.fileBytes a.cpu.external d.cpu.external :=
  traceFrame chk.1.1.1 (fun p v mem hp => chk.1.1.2.1.2 p v mem (.inl (.inr hp)))
    (fun _ hp => by
      first
        | exact Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp))
        | exact Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp))
        | exact SlotModel.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp)))

theorem MapTameTick.guarded (hw : valid w) (chk : MapTameTick w e sig base s va t a d o) :
    RunService.GuardedCpu w e sig t a d o := by
  have tr := chk.1.1.1
  have log := tr.replays
  have off := mapStoresOffNic hw chk.1
  have empty : o.mmioWrites = [] := tr.trace.quiet.1.2.2
  refine ⟨⟨tr.priv.1,empty,?_,?_⟩,?_,log,(RunService.FlagSkip.ofSafe chk.2.2.2.2.2.2 : RunService.FlagSkip e sig t a d o)⟩
  · exact RunService.cpu_frame log (fun p u mem hp => off p u mem (.inl hp))
  · refine ⟨fun ev hit => by rw [empty] at hit; simp at hit,?_⟩
    exact RunService.cpu_frame log (fun p u mem hp => off p u mem (configNic hw hp))
  · exact RunService.cpu_frame log off

theorem MapTameTick.resources (hw : valid w) (chk : MapTameTick w e sig base s va t a d o)
    (io : DwordCompare.Write.Resources a.cpu.external) :
    DwordCompare.Write.Resources d.cpu.external := by
  have tr := chk.1.1.1
  have fr : Frame DwordCompare.Write.layoutByte a.cpu.external d.cpu.external :=
    traceFrame tr (mapStoresOffLayout chk.1)
      (fun _ hp => Direct.Inputs.stable hw hp.records.input)
  have back := HighCert.replayPresent tr.trace.edge tr.replays
  exact io.keep fr (fun p _ hp => back p hp)

theorem MapTameTick.tables (chk : MapTameTick w e sig base s va t a d o) :
    UserRun.TableFrame a d :=
  chk.1.1.1.descriptors

structure MapVmTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  checked : CheckedTick w e sig model k a c o
  strong : StrongTick w e sig model k a c o
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))
  roles : Frame Registry.roleBytes a.cpu.external c.cpu.external
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  skip : Registry.PC.skip a
  guarded : RunService.GuardedCpu w e sig k a c o
  resources : DwordCompare.Write.Resources a.cpu.external →
    DwordCompare.Write.Resources c.cpu.external
  prior : UserRun.Prior sig (k+1) c
  tables : UserRun.TableFrame a c

theorem MapTameTick.vmLike (hw : valid w)
    (chk : MapTameTick w e sig base s va t a d o) : MapVmTick w e sig base t a d o :=
  ⟨chk.2.2.2.1,chk.2.2.2.2.1,chk.2.2.2.2.2.2,chk.roles hw,chk.files hw,chk.1.1.2.2.2,
    chk.1.1.2.2.1,chk.guarded hw,chk.resources hw,chk.1.1.1.prior,chk.tables⟩

end Kernel.Proofs.Direct.SlotModel.Selected
