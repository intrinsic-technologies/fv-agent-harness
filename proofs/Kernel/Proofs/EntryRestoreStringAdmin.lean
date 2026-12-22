import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.NicExecAdminCursor
import Kernel.Proofs.FlowCertFeatureScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i j k l : Nat}

theorem flowSpanES (path : Span e sig (FlowCert.Guarded w e sig) i b j c) :
    c.cpu.ES = b.cpu.ES :=
  path.fold (fun _ x => x.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev edge q => (flowES edge q.1).trans prev)

theorem flowStored (path : Span e sig (FlowCert.Guarded w e sig) i b j c)
    (flags : ∃ f : StatusFlags, c.cpu.RFLAGS = f.store b.cpu.RFLAGS) : StringStep b c := by
  obtain ⟨f,hf⟩ := flags
  exact ⟨flowSpanES path,(congrArg dfBit hf).trans (dfBit_store f _)⟩

theorem guardedSame (path : Span e sig (NicExec.Guarded w e sig) i b j c)
    (flags : c.cpu.RFLAGS = b.cpu.RFLAGS) : StringStep b c :=
  ⟨path.fold (fun _ x => x.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ q => (quietES q.1).trans prev),congrArg dfBit flags⟩

theorem adminHistory (h : NicExec.AdminHistory w e sig i b k a l d j c) :
    StringStep b c :=
  (flowStored h.zero h.cleared.flags).trans
    ((through h.bar (fun _ _ _ _ wr => bar wr)).trans (guardedSame h.call h.entry.flags))

theorem admin (out : NicExec.AdminStart w e sig i b j c) : StringStep b c := by
  obtain ⟨_,_,_,_,h⟩ := out.history
  exact adminHistory h

theorem copied {src : Addr} {head : Nat} (path : Span e sig (FlowCert.Guarded w e sig) i b j c)
    (out : FlowCert.AdminCopied w e src head b c) : StringStep b c :=
  flowStored path out.flags

theorem queue (path : Span e sig (FlowCert.Guarded w e sig) i b j c)
    (clear : FlowCert.QueueCleared w e b d) (entry : FlowCert.QueueEntry w e d c) :
    StringStep b c := by
  obtain ⟨f,hf⟩ := clear.flags
  exact flowStored path ⟨f,entry.flags.trans hf⟩

theorem feature {q : FlowCert.FeatureReq} (path : Span e sig (NicExec.Guarded w e sig) i b j c)
    (out : FlowCert.FeatureEntry w e q b c) : StringStep b c :=
  guardedSame path out.flags

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
