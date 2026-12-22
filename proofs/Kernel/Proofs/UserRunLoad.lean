import Kernel.Proofs.UserRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.FaultDispatch (Owner)
open ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k m : Nat} {b c : PlatformState} {ip sp : Addr} {up : Bool}

theorem AtUser.pidAt (src : AtUser w sig k 0 c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c)
    (tables : TableFrame b c)
    (first : Registry.FirstState (traceWith e sig b) k)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k c)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (before : RunNmi.UserPauses 0 w e sig k c m (traceWith e sig b m))
    (ready : RunNmi.Resumed 0 w e sig b m (traceWith e sig b m))
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 0)
    (b1 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 31 0)
    (b2 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 2#64).toNat 0 0)
    (b3 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 3#64).toNat 0 0)
    (b4 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 4#64).toNat 0 0) :
    let s := traceWith e sig b
    let d := s (m+1)
    Span e sig (UserEdge w e sig b 0) k c (m+1) d ∧
      Transition w e sig b m (s m) 0 d (obsWith e sig b m) ∧
      AtUser w sig (m+1) 0 d ∧ d.cpu.RIP = BitVec.add c.cpu.RIP 5#64 ∧
      regRax d.cpu = 31 ∧ d.cpu.Debug_Single_Step_Trap_Detected = false ∧
      Owner 0 d ∧ Roles s (m+1) ∧ FsRun.Balanced d.cpu.external ∧
      TableFrame b d ∧
      (if up then RunService.Managed e sig b 0 (m+1) d else RunService.Unused e sig b (m+1) d) ∧
      Span e sig (RunEdge w e sig) 0 b (m+1) d ∧
      ∀ va u, userMappedByte d.cpu.external va u 0 ↔ userMappedByte c.cpu.external va u 0 := by
  obtain ⟨owner,roles,files⟩ := src.firstOwner first out.state
  obtain ⟨single,tf⟩ := RunNmi.firstDebug out
  obtain ⟨history,_,device,own,later,balanced,bytes⟩ :=
    src.launchPauses hb path up dev owner roles files before
  have x0 := (bytes _ _).mpr b0
  have x1 := (bytes _ _).mpr b1
  have x2 := (bytes _ _).mpr b2
  have x3 := (bytes _ _).mpr b3
  have x4 := (bytes _ _).mpr b4
  rw [← before.rip] at x0 x1 x2 x3 x4
  have clear := before.single single
  obtain ⟨move,tick,next,pc,number,dbg,kept⟩ :=
    ready.user.mappedPid ready.boundary (ready.canFetch clear) (launchBoundary up device)
      x0 x1 x2 x3 x4
  have atM := at_prefix ready.boundary
  obtain ⟨newOwner,newRoles,newFiles⟩ :=
    move.registry atM ready.user.ready.slot.user.cpl own later balanced
  exact ⟨history.snoc move.edge tick,move,next,
    pc.trans (congrArg (fun a => BitVec.add a 5#64) before.rip),number,
    (dbg clear (before.tf.trans tf)).1,newOwner,newRoles,newFiles,
    (tables.trans before.tables).trans (move.tables atM),
    move.launchDevice ready.boundary ready.user up device tick,
    ready.boundary.inv.1.snoc move.edge move.run,fun va u => (kept va u).trans (bytes va u)⟩

end Kernel.Proofs.Direct.UserRun
