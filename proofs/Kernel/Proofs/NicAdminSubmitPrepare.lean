import Kernel.Proofs.NicAdminSubmitCompletion

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {s a ret : Addr} {h i : Nat} {cmd : ByteArray}

structure Preserved (h : Nat) (b c : PlatformState) : Prop where
  ready : ReadyToSubmit h c
  mem : Frame (Completion h) b.cpu.external c.cpu.external

theorem Preserved.trans (left : Preserved h b c) (right : Preserved h c d) :
    Preserved h b d := ⟨right.ready,left.mem.trans right.mem⟩

theorem Preserved.acq (p : Preserved h b c) :
    Frame DmaRun.AcqArea b.cpu.external c.cpu.external := p.mem.mono fun _ hp => .inl hp

theorem Preserved.rx (p : Preserved h b c) (lt : h < 10) :
    Frame RunService.CqPage b.cpu.external c.cpu.external :=
  p.mem.mono fun _ hp => .inr ⟨lt,hp⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
