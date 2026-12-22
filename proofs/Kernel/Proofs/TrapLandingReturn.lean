import Kernel.Proofs.TrapLandingResume
import Kernel.Proofs.UserFaultSysService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open DescriptorRead
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {a b c d z : PlatformState} {o : StepObs} {y : View} {i : Fin 16}

structure AtReturn (c d a : PlatformState) : Prop where
  pc : a.cpu.RIP = 0x207221
  cs : a.cpu.CS = kcs
  ss : a.cpu.SS = kss
  rsp : regRsp a.cpu = 0x121ffd8
  regs : a.cpu.GPR = d.cpu.GPR
  frame : Frame Inputs d.cpu.external a.cpu.external
  ist : KernelFrame (regRsp c.cpu) (maskedFlags c.cpu.RFLAGS) a.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeReturn.atReturn (p : BeforeReturn (view d) c.cpu.RFLAGS y)
    (h : UserRun.KernelSaved c d) (q : CallClean c) (mt : Trap.Matches y (view a))
    (cs : a.cpu.CS = kcs) (ss : a.cpu.SS = kss) : AtReturn c d a := by
  have regs : a.cpu.GPR = d.cpu.GPR := mt.regs.trans p.regs
  refine ⟨mt.pc.trans p.pc,cs,ss,?_,regs,p.frame.trans mt.ordinary.mem,?_⟩
  · unfold regRsp
    rw [regs]
    exact h.rsp
  · apply (p.saved (saved_frame h q)).frame
    apply mt.mem.mono
    intro x hx
    exact .inr (by unfold Trap.Ist; unfold Window at hx; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem AtReturn.raise (p : AtReturn c d b) (s : Option AsyncSignal) :
    AtReturn c d (raiseSignal s b) := by
  rcases s with _ | (_ | _) <;> exact ⟨p.pc,p.cs,p.ss,p.rsp,p.regs,p.frame,p.ist⟩

theorem AtReturn.returning (p : AtReturn c d a) (he : EnvValid c6iMetalLayout e)
    (h : Ready w e a) (clear : ¬ Resume.Pending a) :
    Returning (bindAt e a) (regRsp c.cpu) (maskedFlags c.cpu.RFLAGS) (input e a) := by
  letI : Bindings := bindAt e a
  exact ⟨(h.cpuInput clear).armed,h.code,p.pc,h.tables,p.ist,h.nt,h.vmx,p.cs,
    (Segments.kernel p.cs p.ss).loadedSS,p.rsp,InterruptBuffer.ordered he a.tsc⟩

theorem AtReturn.step (p : AtReturn c d b) (he : EnvValid c6iMetalLayout e)
    (q : CallClean c) (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig k) b)) :
    ∃ z o, Edge e sig k b z o ∧
      Resumed w e (raiseSignal (sig k) b) (regRsp c.cpu) c.cpu.RFLAGS z o ∧
      Resume.Carries sig k b z := by
  have ready := h.raise (sig k)
  have iret := (p.raise (sig k)).returning he ready clear
  let a := raiseSignal (sig k) b
  let t := result e a (regRsp c.cpu) (maskedFlags c.cpu.RFLAGS)
  have r : Resumed w e a (regRsp c.cpu) c.cpu.RFLAGS (complete e a t).1 (complete e a t).2 :=
    ⟨ready,q.clean,iret,iret.service ready⟩
  exact ⟨_,_,r.svc.exactStep,r,r.carries⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AtReturn.restore (p : AtReturn c d a) (h : UserRun.KernelSaved c d) :
    Vector.set a.cpu.GPR (gprIndex 4) (regRsp c.cpu) = c.cpu.GPR := by
  rw [p.regs,h.regs]
  apply Vector.ext
  intro j hj
  by_cases sp : j = 4
  · subst j
    simp [regRsp]
  · simp

structure Restored (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (c d z : PlatformState) : Prop where
  ready : Ready w e z
  kernel : KernelState z
  back : UserRun.TrapBacked z.cpu.external
  kept : Kept d z
  data : DataKept d z
  root : z.cpu.CR3 = c6iMetalLayout.slotPml4 i
  pc : z.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip
  regs : z.cpu.GPR = c.cpu.GPR
  clean : Clean z.cpu.RFLAGS
  debug : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = c.cpu.IA32_DEBUGCTL.extractLsb' 2 1
  frame : Frame Inputs d.cpu.external z.cpu.external

theorem AtReturn.restored (p : AtReturn c d b) (h : UserRun.KernelSaved c d)
    (trap : UserRun.Trap i d) (back : UserRun.TrapBacked b.cpu.external)
    (kept : Kept d b) (data : DataKept d b)
    (r : Resumed w e (raiseSignal (sig k) b) (regRsp c.cpu) c.cpu.RFLAGS z o) :
    Restored w e i c d z := by
  have pa := p.raise (sig k)
  have keep := (kept.trans (Kept.raise b (sig k))).trans r.kept
  have same := (data.trans (DataKept.raise b (sig k))).trans r.data
  obtain ⟨regs,pc,cs,ss,_⟩ := r.registers
  refine ⟨r.ready,⟨.inl cs,ss,same.segments trap.segments⟩,r.back ?_,keep,same,
    keep.root.trans trap.root,pc,regs.trans (pa.restore h),r.cleanFlags,?_,pa.frame.trans r.frame⟩
  · rw [(raised_fields (sig k) b).2.2.2.2.1]
    exact back
  · rw [same.debugctl]
    exact h.debug

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
