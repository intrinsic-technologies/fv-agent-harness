import Kernel.Proofs.NicExecQueueBranch
import Kernel.Proofs.RegistryPCMixed
import Kernel.Proofs.FlowCertSubmitResume
import Kernel.Proofs.NicExecQueueReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i n : Nat} {m : Ram} {r : Regs}
  {cmd : ByteArray} {ret prior : Addr}

structure AdminCall (w : InitialWorld) (e : PlatformEnv) (cmd : ByteArray)
    (ret : Addr) (b c : PlatformState) : Prop where
  entry : ∃ a, NextCall w e cmd ret b a ∧ FlowCert.SubmitStart w e cmd ret a c

theorem AdminCall.frame (call : AdminCall w e cmd ret b c) :
    Frame (fun p => Resume.StableByte w p ∧ Outside p ∧ FlowCert.submitOutside p)
      b.cpu.external c.cpu.external := by
  obtain ⟨_,next,start⟩ := call.entry
  exact (next.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩).trans
    (start.frame.mono fun _ hp => ⟨hp.1,hp.2.2⟩)

theorem AdminCall.savedBase (call : AdminCall w e cmd ret b c) :
    ∃ a, FlowCert.SubmitStart w e cmd ret a c ∧
      a.cpu.GPR[5] = 0x123ffd0 ∧ a.cpu.GPR[14] = b.cpu.GPR[14] := by
  obtain ⟨a,next,start⟩ := call.entry
  obtain ⟨_,called⟩ := next.called
  exact ⟨a,start,called.bp,next.regs 14 (by decide) (by decide)⟩

def Reentered (w : InitialWorld) (e : PlatformEnv) (r : Regs) (prior : Addr)
    (cmd : ByteArray) (ret : Addr) (b c : PlatformState) : Prop :=
  ∃ d, FlowCert.SubmitResult w e r prior 1 b d ∧ AdminCall w e cmd ret d c

theorem Reentered.savedBase (h : Reentered w e r prior cmd ret b c) :
    ∃ a, FlowCert.SubmitStart w e cmd ret a c ∧
      a.cpu.GPR[5] = 0x123ffd0 ∧ a.cpu.GPR[14] = r[14] := by
  obtain ⟨d,done,call⟩ := h
  obtain ⟨a,start,bp,base⟩ := call.savedBase
  exact ⟨a,start,bp,base.trans done.r14⟩

theorem Reentered.frame (h : Reentered w e r prior cmd ret b c) :
    Frame (fun p => Resume.StableByte w p ∧ Outside p ∧ FlowCert.submitOutside p)
      b.cpu.external c.cpu.external := by
  obtain ⟨_,done,call⟩ := h
  exact (done.frame.mono fun _ hp => hp.1).trans call.frame

end Kernel.Proofs.Direct.NicExec.Queue
