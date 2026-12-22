import Harness.Proofs.ServiceLaunch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Launch
open Kernel.Spec.Elf

def snapshot (m : Memory) (base len : Nat) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin len => m (base+i.val))⟩

def consume (p file : ByteArray) :=
  (result p file,snapshot (erase (baByte p) 0 4096) 0 4096)

end JobChannel.HTTPS.Agent.ServiceElf.Launch
