import Harness.Proofs.ProcessTransportConnectSetup
import Harness.Proofs.ProcessTransportConnectReset
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s : X86.State σ} {x : Word}

theorem GlobalAccess.reset (a : GlobalAccess s) : ResetAccess s :=
  ⟨a.write (by decide),a.write (by decide),a.write (by decide),a.write (by decide),
    a.write (by decide),a.write (by decide),a.write (by decide),a.write (by decide),
    a.write (by decide),a.write (by decide),a.write (by decide)⟩

theorem GlobalAccess.config (a : GlobalAccess s) (r0 : DataReadable s x 8)
    (r8 : DataReadable s (x+8) 8) (r16 : DataReadable s (x+16) 8) : ConfigAccess s x :=
  ⟨r0,r8,r16,a.write (by decide),a.write (by decide),a.write (by decide)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
