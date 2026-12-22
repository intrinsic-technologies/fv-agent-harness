import Kernel.Proofs.ProcessPipeCallWriteRows

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (tailAt)

inductive Effect (p : Fin 16) (n : Nat) (m : Ram) (t : Nat) (a c : PlatformState)
    (o : StepObs) : Prop where
  | still : Frame FsRun.Records a.cpu.external c.cpu.external → Effect p n m t a c o
  | put {i : Nat} {r : Ram} {v : BitVec 8} :
      a.cpu.CPL = 0 → a.cpu.RIP = 0x2028a2 → i < n →
      Pipe.WriteBytes p m i r → Frame FsRun.Records r a.cpu.external →
      Frame FsRun.Records (memStore r (tailAt m p i) v) c.cpu.external →
      Effect p n m t a c o
  | raise {r : Ram} :
      a.cpu.CPL = 0 → a.cpu.RIP = 0x2028b4 → a.cpu.GPR[0] = Pipe.countAddr p →
      Pipe.WriteBytes p m n r → Frame FsRun.Records r a.cpu.external →
      Frame FsRun.Records (Pipe.writeRam p n m r) c.cpu.external →
      Effect p n m t a c o

end Kernel.Proofs.Direct.ChildData
