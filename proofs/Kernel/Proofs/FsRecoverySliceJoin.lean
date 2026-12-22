import Kernel.Proofs.FsRunFrame

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem SameChannels.trans {m n r : Ram} (h : SameChannels m n) (g : SameChannels n r) :
    SameChannels m r :=
  ⟨fun i d => (h.fd i d).trans (g.fd i d),
   fun j => (h.refs j).trans (g.refs j),
   fun j => (h.kind j).trans (g.kind j),
   fun j => (h.obj j).trans (g.obj j),
   fun p => (h.used p).trans (g.used p)⟩

end Kernel.Proofs.Direct.FsRun
