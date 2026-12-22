import Kernel.Proofs.UserRunLoad
import Kernel.Proofs.UserRunCaller

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k m j : Nat} {b c : PlatformState} {ip sp : Addr} {up : Bool}

theorem AtUser.firstRequestAt (src : AtUser w sig k 0 c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c)
    (tables : TableFrame b c)
    (first : Registry.FirstState (traceWith e sig b) k)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k c)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (before : RunNmi.UserPauses 0 w e sig k c m (traceWith e sig b m))
    (ready : RunNmi.Resumed 0 w e sig b m (traceWith e sig b m))
    (pauses : RunNmi.UserPauses 0 w e sig (m+1) (traceWith e sig b (m+1)) j (traceWith e sig b j))
    (req : RunNmi.Resumed 0 w e sig b j (traceWith e sig b j))
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 0)
    (b1 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 31 0)
    (b2 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 2#64).toNat 0 0)
    (b3 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 3#64).toNat 0 0)
    (b4 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 4#64).toNat 0 0)
    (b5 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 5#64).toNat 0x0f 0)
    (b6 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 6#64).toNat 5 0) :
    let s := traceWith e sig b
    Transition w e sig b m (s m) 0 (s (m+1)) (obsWith e sig b m) ∧
      AtUser w sig (m+1) 0 (s (m+1)) ∧ regRax (s (m+1)).cpu = 31 ∧
      Span e sig (UserEdge w e sig b 0) k c (j+1) (s (j+1)) ∧
      IssuedCall w e sig b j 0 3 (BitVec.add c.cpu.RIP 7#64) ∧
      Transition w e sig b j (s j) 0 (s (j+1)) (obsWith e sig b j) ∧
      regRax (s j).cpu = 31 ∧ TableFrame b (s (j+1)) ∧
      (if up then RunService.Managed e sig b 0 (j+1) (s (j+1))
        else RunService.Unused e sig b (j+1) (s (j+1))) ∧
      Span e sig (UserEdge w e sig b 0) k c j (s j) ∧
      Span e sig (RunEdge w e sig) 0 b (j+1) (s (j+1)) := by
  obtain ⟨history,load,cpu,pc,number,single,owner,roles,files,t,device,p,bytes⟩ :=
    src.pidAt hb path tables first out dev before ready b0 b1 b2 b3 b4
  have x5 := (bytes _ _).mpr b5
  have x6 := (bytes _ _).mpr b6
  have next : BitVec.add (traceWith e sig b (m+1)).cpu.RIP 1#64 = BitVec.add c.cpu.RIP 6#64 := by
    rw [pc]
    exact BitVec.add_assoc c.cpu.RIP 5#64 1#64
  rw [← pc] at x5
  rw [← next] at x6
  obtain ⟨between,step,edge,issue,afterTables,afterDev,full⟩ :=
    cpu.callAt hb p t up device owner roles files pauses req single x5 x6
  have ret : BitVec.add (traceWith e sig b (m+1)).cpu.RIP 2#64 = BitVec.add c.cpu.RIP 7#64 := by
    rw [pc]
    exact BitVec.add_assoc c.cpu.RIP 5#64 2#64
  rw [ret] at issue
  have prior := history.trans between
  refine ⟨load,cpu,number,prior.snoc step.edge edge,issue,step,?_,afterTables,afterDev,prior,full⟩
  unfold regRax
  rw [pauses.gpr]
  exact number

end Kernel.Proofs.Direct.UserRun
