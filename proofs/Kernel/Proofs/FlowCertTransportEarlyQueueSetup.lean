import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.NicExecProtectedCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Queue
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

early_guard NicExec.Queue.txCq
early_guard NicExec.Queue.txSq
early_guard NicExec.Queue.rxCq
early_guard NicExec.Queue.rxSq

variable {ret : Addr} {cmd : ByteArray}

theorem scheduleEntryKept {x : View} (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (proof : Guard n (view b) (NicExec.Queue.Call ret x)) (reg : KeepsRegs [0] b.cpu.GPR x.regs)
    (fl : x.flags = b.cpu.RFLAGS) (payload : Bytes x.ram 0x123ff60 64 (fun i => cmd[i]!))
    (fr : Frame NicExec.Queue.Outside b.cpu.external x.ram) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b (fun _ c => NicExec.Queue.Entry w e cmd ret b c) := by
  apply (pcHistory (followGuard (sig := sig) (i := i) he h.toReady proof)).weaken
  rintro j c ⟨path,_,live,y,done,hc,kept⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ g => g.1.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ NicExec.Queue.Outside p)
      b.cpu.external c.cpu.external :=
    Frame.trans ((done.frame (b := b) fr).mono fun _ hp => hp.2) (kept.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold NicExec.Queue.Outside Window
    omega
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨readyAfter h quiet live tables,hc.pc.trans done.pc,by rw [regs]; exact done.sp,
    by rw [regs]; exact done.bp,by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    ?_,hc.flags.trans (done.flags.trans fl),?_,?_,frame⟩
  · rw [regs]
    intro j hj free
    exact (done.regs j hj (by simp at free ⊢; omega)).trans (reg j hj (by simp at free ⊢; omega))
  · apply (NicExec.Queue.Call.bytes (cmd := cmd) done payload).frame hc.mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · have word : WordAt y.ram 0x123fe88 ret := by rw [done.ram]; exact WordAt.write _ _ _
    apply word.frame hc.mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem txCqEntryKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f24) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 16 i b
      (fun _ c => NicExec.Queue.Entry w e FlowCert.txCqBytes 0x208f91 b c) :=
  scheduleEntryKept (cmd := FlowCert.txCqBytes) he h (Checked.NicExec.Queue.txCq (x := view b) pc sp bp)
    (KeepsRegs.refl _ _) rfl
    (cqBytes b.cpu.external 2 0x1603000) (cqFrame b.cpu.external 2 0x1603000)

theorem txSqEntryKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208fab) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (read : memLoad b.cpu.external 0x123fee0 16 = 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 19 i b
      (fun _ c => NicExec.Queue.Entry w e FlowCert.txSqBytes 0x209028 b c) :=
  scheduleEntryKept (cmd := FlowCert.txSqBytes) he h (Checked.NicExec.Queue.txSq (x := view b) pc sp bp read)
    (keepId (view b) 0) rfl
    (sqBytes b.cpu.external 0x20 0 0x1604000) (sqFrame b.cpu.external 0x20 0 0x1604000)

theorem rxCqEntryKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209030) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 16 i b
      (fun _ c => NicExec.Queue.Entry w e FlowCert.rxCqBytes 0x20909d b c) :=
  scheduleEntryKept (cmd := FlowCert.rxCqBytes) he h (Checked.NicExec.Queue.rxCq (x := view b) pc sp bp)
    (KeepsRegs.refl _ _) rfl
    (cqBytes b.cpu.external 4 0x1605000) (cqFrame b.cpu.external 4 0x1605000)

theorem rxSqEntryKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x2090b7) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (read : memLoad b.cpu.external 0x123fee0 16 = 1) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 19 i b
      (fun _ c => NicExec.Queue.Entry w e FlowCert.rxSqBytes 0x209134 b c) :=
  scheduleEntryKept (cmd := FlowCert.rxSqBytes) he h (Checked.NicExec.Queue.rxSq (x := view b) pc sp bp read)
    (keepId (view b) 1) rfl
    (sqBytes b.cpu.external 0x40 1 0x1606000) (sqFrame b.cpu.external 0x40 1 0x1606000)

theorem entryStringKept (plan : Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b
    (fun _ c => NicExec.Queue.Entry w e cmd ret b c)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.Entry w e cmd ret b c) := by
  apply (pcHistory plan).weaken
  rintro j c ⟨path,_,entry⟩
  have es := path.fold (fun _ x => x.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ q => (EntryRestore.Handoff.quietES q.1.1).trans prev)
  exact ⟨⟨es,congrArg dfBit entry.flags⟩,entry⟩

theorem firstCallStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f24) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 16 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.Entry w e FlowCert.txCqBytes 0x208f91 b c) :=
  entryStringKept (txCqEntryKept he h pc sp bp)

end Kernel.Proofs.Direct.NetRun.Early
