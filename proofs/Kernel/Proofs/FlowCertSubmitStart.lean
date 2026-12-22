import Kernel.Proofs.NicExecQueuePlan
import Kernel.Proofs.FlowCertSubmitEnter
import Kernel.Proofs.FlowCertSubmitTest
import Kernel.Proofs.NicExecAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure SubmitStart (w : InitialWorld) (e : PlatformEnv) (cmd : ByteArray) (ret : Addr)
    (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209d70
  sp : c.cpu.GPR[4] = 0x123fde8
  bp : c.cpu.GPR[5] = 0x123fe80
  bx : c.cpu.GPR[3] = 0x123fed8
  r14 : c.cpu.GPR[14] = 0x123ff60
  rdi : c.cpu.GPR[7] = 0x123ff60
  rsi : c.cpu.GPR[6] = 0x123fed8
  dx : c.cpu.GPR[2] = 0xb2d05e00
  cx : c.cpu.GPR[1] = 0x17d78400
  regs : KeepsRegs [1,2,3,4,5,14] b.cpu.GPR c.cpu.GPR
  bytes : Bytes c.cpu.external 0x123ff60 64 (fun i => cmd[i]!)
  word : WordAt c.cpu.external 0x123fde8 0x209f53
  saved : SubmitSaved b.cpu.GPR ret c.cpu.external
  frame : Frame (fun p => Resume.StableByte w p ∧ submitOutside p) b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState}
variable {sig : SignalSchedule} {i : Nat} {cmd : ByteArray} {ret : Addr}

theorem SubmitStart.command (h : SubmitStart w e cmd ret b c) (j : Nat) (hj : j < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 j) = some cmd[j]! := by
  have di : (view c).reg 7 = BitVec.ofNat 64 0x123ff60 := h.rdi
  rw [di,← BitVec.ofNat_add]
  exact h.bytes j hj

theorem SubmitStart.reads (h : SubmitStart w e cmd ret b c) : SubmitInput cmd c.cpu.external :=
  .ofBytes h.bytes

theorem SubmitStart.ofEntry {j : Nat} {y : View}
    (entry : NicExec.Queue.Entry w e cmd ret a b)
    (path : Span e sig (NicExec.Guarded w e sig) i b j c) (live : Live.Ready w e c)
    (done : SubmitEntry (view b) y) (hc : Matches y (view c))
    (kept : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    SubmitStart w e cmd ret b c := by
  have h := entry.ready
  have quiet : Span e sig (NicExec.Quiet w e sig) i b j c := path.map fun _ _ _ _ _ g => g.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ submitOutside p)
      b.cpu.external c.cpu.external := fun p hp => (kept p hp.1).trans (done.frame p hp.2)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (by simp [Inputs,hp]),?_⟩
    unfold BootPT.area at hp
    unfold submitOutside Window
    omega
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨NicExec.readyAfter h quiet live tables,hc.pc.trans done.pc,
    by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.bx,by rw [regs]; exact done.r14,
    by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    by rw [regs]; exact done.dx,by rw [regs]; exact done.cx,
    by rw [regs]; exact done.regs,?_,?_,?_,frame⟩
  · apply entry.bytes.frame frame (by decide)
    intro p hp
    unfold Window at hp
    refine ⟨Inputs.stable h.cpu.world (.inl ?_),?_⟩
    · unfold Workspace
      omega
    · unfold submitOutside Window
      omega
  · apply done.ret.frame hc.mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · apply (done.saved entry.word).frame
    apply hc.mem.mono
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega

end Kernel.Proofs.Direct.FlowCert
