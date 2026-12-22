import Kernel.Proofs.UserMapRunTrapPlan
import Kernel.Proofs.SlotModelPrior
import Kernel.Proofs.SlotModelTrapSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ReloadWrite (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop extends ReloadChecked w e sig i b c o where
  world : valid w
  pc : b.cpu.RIP = 0x2074ec
  target : c.cpu.RIP = 0x2074ef
  fixed : fixedPart c.cpu = fixedPart (raiseSignal (sig i) b).cpu
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  log : storesAt e (raiseSignal (sig i) b) = []
  source : SlotModel.Ready w e b ∧ ∃ s : Fin 16,
    b.cpu.GPR[7] = c6iMetalLayout.slotPml4 s ∧ b.cpu.CR3 = c6iMetalLayout.slotPml4 s

inductive ReloadEvent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop
  | kernel : SlotModel.KernelChecked w e sig k a c o → ReloadEvent w e sig k a c o
  | trap : SlotModel.Trap.Checked w e sig k a c o → ReloadEvent w e sig k a c o
  | write : ReloadWrite w e sig k a c o → ReloadEvent w e sig k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
variable {b c : PlatformState} {o : StepObs} {s : Fin 16}

theorem reload_write (ready : SlotModel.Ready w e b)
    (pc : b.cpu.RIP = 0x2074ec) (arg : b.cpu.GPR[7] = c6iMetalLayout.slotPml4 s)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (edge : Edge e sig i b c o) (checked : ReloadChecked w e sig i b c o) :
    ReloadWrite w e sig i b c o := by
  let z := raiseSignal (sig i) b
  letI : Bindings := bindAt e z
  have hz : SlotModel.Ready w e z := ready.raise _
  have ipZ : z.cpu.RIP = 0x2074ec := (congrArg View.pc (view_raise (sig i) b)).trans pc
  have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s :=
    (congrArg (fun v : View => v.regs[7]) (view_raise (sig i) b)).trans arg
  have rootZ := (SlotModel.Kept.raise b (sig i)).root.trans root
  have issue := reload_issue hz clear ipZ argZ rootZ
  have svc := issue.service hz.world hz.precise hz.dma hz.bar hz.core.rpl hz.core.priv
  have eq := PlatformStepResult.next.inj (edge.symm.trans svc.exactStep)
  have actual : Nmi.LiveServiced w e z (Schedule.switched e z (some s)) c o := by
    rw [eq.1,eq.2]
    exact svc
  have ram : (Schedule.switched e z (some s)).external.ram = b.cpu.external :=
    issue.ram.trans (raised_fields (sig i) b).2.2.2.2.1
  refine ⟨checked,ready.world,pc,Eq.trans (congrArg (·.RIP) actual.cpu) issue.raw.pc,
    issue.fixed actual,clear,?_,?_,issue.log,⟨ready,s,arg,root⟩⟩
  · rw [← ram]
    exact actual.frame.mono fun _ hp => hp.2
  · have book := (Schedule.reload_step (hz.cpuInput clear) ipZ hz.vmx (some s) argZ rootZ).2.2
    exact Eq.trans (congrArg (·.MXCSR) actual.cpu)
      (Eq.trans (congrArg (·.MXCSR) book) (SlotModel.raised_mxcsr b (sig i)))

namespace ReloadEvent

theorem checked (h : ReloadEvent w e sig i b c o) : ReloadChecked w e sig i b c o := by
  cases h with
  | kernel p => exact .ofKernel p
  | trap p => exact .ofTrap p
  | write p => exact p.toReloadChecked

theorem prior (h : ReloadEvent w e sig i b c o) : UserRun.Prior sig (i+1) c := by
  cases h with
  | kernel p => exact .kernel p
  | trap p => exact p.prior
  | write p => exact .fixed p.clear p.fixed

theorem descriptors (h : ReloadEvent w e sig i b c o) : UserRun.TableFrame b c := by
  cases h with
  | kernel p => exact .kernel p
  | trap p => exact p.descriptors
  | write p => exact .stable p.world p.frame

theorem slot (h : ReloadEvent w e sig i b c o) (hw : valid w) (s : Fin 16) :
    Frame (c6iMetalLayout.slotRange s).contains b.cpu.external c.cpu.external := by
  have off := SlotModel.NanoTime.slot_outside hw s
  cases h with
  | kernel p =>
    rcases p with pause | ⟨_,ret⟩
    · exact pause.stable.mono fun a ha => (off a ha).1
    obtain ⟨_,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig i) b).2.2.2.2.1] at cpu
    exact (cpu.mono fun a ha => (off a ha).2).trans (svc.frame.mono fun a ha => (off a ha).1.2)
  | trap p => exact p.slot hw s
  | write p => exact p.frame.mono fun a ha => (off a ha).1

theorem tables (path : Span e sig (ReloadEvent w e sig) i b j c) : UserRun.TableFrame b c :=
  path.fold (fun _ a => UserRun.TableFrame b a) (Frame.refl _) fun _ _ _ _ prev _ step =>
    prev.trans step.descriptors

theorem memoryFrom (path : Span e sig (ReloadEvent w e sig) i b j c) (hc : SlotModel.Ready w e c)
    (keep : SlotModel.Kept b c) (old : UserRun.UserMemory b.cpu.external)
    (back : UserRun.TrapBacked c.cpu.external) : UserRun.UserMemory c.cpu.external := by
  refine ⟨old.holes.slot keep.tables,old.installed.frame (tables path).fields,back,hc.backed,fun s => ?_⟩
  exact path.fold (fun _ a => UserRun.SlotBacked a.cpu.external s) (old.slots s)
    fun _ _ _ _ prev _ step => prev.frame (step.slot hc.world s)

theorem ofKernel (h : SlotModel.KernelChecked w e sig i b c o) : ReloadEvent w e sig i b c o :=
  .kernel h

theorem ofTrap (h : SlotModel.Trap.Checked w e sig i b c o) : ReloadEvent w e sig i b c o :=
  .trap h

theorem priorBlock (path : Span e sig (ReloadEvent w e sig) i b j c)
    (h : UserRun.Prior sig i b) : UserRun.Prior sig j c :=
  path.fold (UserRun.Prior sig) h fun _ _ _ _ _ _ step => step.prior

theorem outside (h : ReloadEvent w e sig i b c o) :
    Frame (fun p => Resume.StableByte w p ∧ ¬ SlotModel.Trap.Workspace p)
      b.cpu.external c.cpu.external := by
  cases h with
  | kernel p =>
    rcases p with pause | ⟨_,ret⟩
    · exact pause.stable.mono fun _ hp => hp.1
    obtain ⟨_,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig i) b).2.2.2.2.1] at cpu
    exact (cpu.mono fun _ hp reg => hp.2 (.inl reg)).trans (svc.frame.mono fun _ hp => hp.1.2)
  | trap p => exact p.outside
  | write p => exact p.frame.mono fun _ hp => hp.1

theorem trapBacking (h : ReloadEvent w e sig i b c o) (hw : valid w)
    (old : UserRun.TrapBacked b.cpu.external) : UserRun.TrapBacked c.cpu.external := by
  have raised : UserRun.TrapBacked (raiseSignal (sig i) b).cpu.external := by
    rw [(raised_fields (sig i) b).2.2.2.2.1]
    exact old
  have preserve (same : Frame (Resume.StableByte w) b.cpu.external c.cpu.external) :
      UserRun.TrapBacked c.cpu.external := by
    apply old.frame
    refine same.mono fun p hp => ⟨?_,fun hit => UserRun.trap_off_nic hw hp
      (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩
    change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at hp
    rw [InterruptFrame.inside]
    omega
  cases h with
  | kernel p =>
    rcases p with pause | ⟨op,ret⟩
    · exact preserve pause.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    have saved (d : Write) : UserRun.TrapBacked (d.ram (raiseSignal (sig i) b).cpu.external) := by
      cases d with
      | none => exact raised
      | store a v => exact fun p hp => memStore_isSome _ a v p (raised p hp)
    have cpu : UserRun.TrapBacked t.external.ram := by
      rw [issue.ram]
      exact saved _
    exact cpu.frame (svc.frame.mono fun _ hp dma =>
      UserRun.trap_off_nic hw hp (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma))
  | trap p =>
    rcases p with pause | ⟨_,ret⟩
    · exact preserve pause.stable
    obtain ⟨_,issue,svc⟩ := ret.bus
    exact issue.backing hw raised svc
  | write p => exact preserve p.frame

theorem memory (path : Span e sig (ReloadEvent w e sig) i b j c) (start : SlotModel.Ready w e b)
    (finish : SlotModel.Ready w e c) (keep : SlotModel.Kept b c)
    (old : UserRun.UserMemory b.cpu.external) : UserRun.UserMemory c.cpu.external :=
  memoryFrom path finish keep old (path.fold (fun _ a => UserRun.TrapBacked a.cpu.external)
    old.trap fun _ _ _ _ prev _ step => step.trapBacking start.world prev)

theorem live (h : ReloadEvent w e sig i b c o) : Live.Tracked w e sig i b c o := h.checked.live

theorem priv (h : ReloadEvent w e sig i b c o) : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := h.checked.priv

theorem root (h : ReloadEvent w e sig i b c o) : c.cpu.CR3 = b.cpu.CR3 := h.checked.root

theorem replays (h : ReloadEvent w e sig i b c o) :
    MacLog.Replays e (raiseSignal (sig i) b) := h.checked.replays

theorem modelReplay (h : ReloadEvent w e sig i b c o) :
    BootPair.ModelReplay w e sig i b := h.checked.modelReplay

theorem run (h : ReloadEvent w e sig i b c o) : RunEdge w e sig i b c o := h.checked.run

end ReloadEvent

end Kernel.Proofs.Direct.UserMap
