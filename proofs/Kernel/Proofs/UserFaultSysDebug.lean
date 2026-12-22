import Kernel.Proofs.UserFaultKernelEdge
import Kernel.Proofs.UserRunSysDebug
import Kernel.Proofs.BootContinuationUser

noncomputable section

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open UserFault (debugResult kernelFrame)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16}

theorem SysDebug.ready (h : SysDebug i c) (he : EnvValid c6iMetalLayout e) :
    UserFault.KernelReady (bindAt e c) i (input e c) := by
  have flat : FlatCode64 c.cpu.CS := h.cs ▸ SysTransition.entryCS_flat
  have priv : 0 ≤ c.cpu.CPL ∧ c.cpu.CPL ≤ 3 := by rw [h.cpl]; decide
  exact ⟨⟨h.machine he,flat,priv,h.system.dr7,h.image.boot,
    .inr ⟨i,h.root,(h.image.slots i).supervisor⟩⟩,h.root,h.tables e,h.memory.installed,
    h.memory.trap,h.dispatch e,h.vmx,h.cpl,h.cs,h.ss,h.movss,h.single,h.task,h.busLock⟩

theorem SysDebug.trapCpu (h : SysDebug i c) (e : PlatformEnv) : TrapCpu (debugResult e c) := by
  have flags := RunNmi.flags_clear c.cpu.RFLAGS
  have rsp := fault_rsp (debugException (input e c)) false UserFault.debugInfo UserFault.debugHardware
  have d := h.dispatch e
  have ss : (debugResult e c).SS = DescriptorRead.kss := h.ss
  refine ⟨h.segments.transfer rfl rfl rfl rfl,rfl,rfl,.inl ss,?_,?_,?_,
    ⟨rfl,d.active,rfl,rfl,rfl,rfl,rfl,rfl,⟨flags.1⟩,⟨flags.2.2.2.1⟩,rfl,rfl⟩,
    d.event,h.free,d.aet,flags.2.1,flags.2.2.1,flags.2.2.2.2,h.vmx,
    ⟨1,UserFault.debugHardware,rfl,rsp⟩⟩
  all_goals rw [ss]; rfl

theorem SysDebug.retired [Kernel.Proofs.NetworkConfig] (h : SysDebug i c) (atK : RunSecurity.At I w e sig b k c) :
    let a := raiseSignal (sig k) c
    Retired w e sig k c i (debugResult e a) ∧ BootPair.ModelReplay w e sig k c ∧
      Ring0StepSafe e a := by
  have ready := (h.raise (sig k)).ready atK.boot.2.1
  exact ⟨UserFault.kernel_retired atK.boot.1 ready,
    (UserFault.kernel_synchronous ready).1.modelReplay atK.boot.1,
    UserFault.kernel_safe ready⟩

def syscallFrame (c : PlatformState) : UserFault.Payload :=
  ⟨true,16,regRsp c.cpu,
    if c.cpu.Repeat_String_Operation then BitVec.or c.cpu.RFLAGS 0x10000 else c.cpu.RFLAGS,
    8,Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip,none⟩

theorem SysDebug.frame (h : SysDebug i c) (e : PlatformEnv) :
    kernelFrame (input e c) = syscallFrame c :=
  UserFault.kernel_frame _ h.cs h.ss h.rip

structure KernelSaved (c d : PlatformState) : Prop where
  pc : d.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 1
  rsp : regRsp d.cpu = 0x121ffd8
  ss : d.cpu.SS = DescriptorRead.kss
  regs : d.cpu.GPR = Vector.set c.cpu.GPR (gprIndex 4) 0x121ffd8
  saved : SlotModel.TrapLanding.Saved (syscallFrame c) d.cpu.external
  debug : d.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = c.cpu.IA32_DEBUGCTL.extractLsb' 2 1
  sti : d.cpu.Event_Blocked.STI_BLOCKING = false

variable [Kernel.Proofs.NetworkConfig]

theorem SysDebug.saved (h : SysDebug i c) (atK : RunSecurity.At I w e sig b k c)
    (r : Retired w e sig k c i (debugResult e (raiseSignal (sig k) c))) :
    let a := raiseSignal (sig k) c
    KernelSaved c (complete e a (debugResult e a)).1 := by
  let a := raiseSignal (sig k) c
  have raised := h.raise (sig k)
  have saved := UserFault.kernel_saved atK r
  dsimp only at saved
  rw [raised.frame e] at saved
  have same : syscallFrame a = syscallFrame c := by
    unfold a
    rcases sig k with _ | (_ | _) <;> rfl
  have gpr : a.cpu.GPR = c.cpu.GPR := by
    unfold a
    rcases sig k with _ | (_ | _) <;> rfl
  have dbg : a.cpu.IA32_DEBUGCTL = c.cpu.IA32_DEBUGCTL := by
    unfold a
    rcases sig k with _ | (_ | _) <;> rfl
  rw [same] at saved
  have sp := fault_rsp (debugException (input e a)) false UserFault.debugInfo UserFault.debugHardware
  refine ⟨rfl,sp,raised.ss,?_,saved,?_,(raised.dispatch e).sti⟩
  · rw [← gpr]
    exact UserFault.kernel_gpr (input e a)
  · rw [← dbg]
    exact UserFault.kernel_busLock (input e a)

theorem SysDebug.delivery (h : SysDebug i c) (atK : RunSecurity.At I w e sig b k c) :
    let a := raiseSignal (sig k) c
    let t := debugResult e a
    let d := (complete e a t).1
    Retired w e sig k c i t ∧ BootPair.ModelReplay w e sig k c ∧ Ring0StepSafe e a ∧
      Trap i d ∧ KernelSaved c d := by
  obtain ⟨r,rep,safe⟩ := h.retired atK
  have regs := r.registers (UserFault.kernel_controls _) rfl
  exact ⟨r,rep,safe,⟨((h.raise (sig k)).trapCpu e).with_ram _,
    regs.registers.2.1.trans h.root,h.image.frame (protected_frame (r.full_frame atK)),
    h.system.transfer regs,UserFault.kernel_memory atK r h.memory⟩,h.saved atK r⟩

theorem SysDebug.edge (h : SysDebug i c) (p : Resume.Boundary (RunPrefix I) w e sig b k c) :
    let a := raiseSignal (sig k) c
    let next := complete e a (debugResult e a)
    RunEdge w e sig k c next.1 next.2 :=
  UserFault.kernel_edge p ((h.raise (sig k)).ready p.boot.2.1)

end Kernel.Proofs.Direct.UserRun
