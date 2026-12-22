import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.UserRunPauses
import Kernel.Proofs.RunNmiFetch
import Kernel.Proofs.RunServiceAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.FaultDispatch (Owner)
open SlotModel.SysTransition (IssuedCall)
open ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {b c d : PlatformState} {i : Fin 16}
  {o : StepObs} {I : Invariant}

theorem launchBoundary (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c) :
    RunService.UserBoundary w e sig b k c := by
  cases up
  · exact .unused dev
  · change RunService.Managed e sig b 0 k c at dev
    exact .between dev.toMarked.toBetween

theorem Transition.launchDevice (tr : Transition w e sig b k c i d o)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : AtUser w sig k i c)
    (up : Bool) (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (tick : UserEdge w e sig b i k c d o) :
    if up then RunService.Managed e sig b 0 (k+1) d else RunService.Unused e sig b (k+1) d := by
  cases up
  · change RunService.Unused e sig b k c at dev
    exact dev.edge p.boot tr.edge tick.quiet.2.2
  · change RunService.Managed e sig b 0 k c at dev
    exact (dev.advance (at_prefix p) src tr).1

theorem AtUser.launchPauses (src : AtUser w sig k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c) (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (balanced : FsRun.Balanced c.cpu.external) (pauses : RunNmi.UserPauses i w e sig k c j d) :
    Span e sig (UserEdge w e sig b i) k c j d ∧ AtUser w sig j i d ∧
      (if up then RunService.Managed e sig b 0 j d else RunService.Unused e sig b j d) ∧
      Owner i d ∧ Roles (traceWith e sig b) j ∧ FsRun.Balanced d.cpu.external ∧
      ∀ va u, userMappedByte d.cpu.external va u i ↔ userMappedByte c.cpu.external va u i := by
  cases up
  case true => exact src.afterPauses hb path (h := 0) dev owner roles balanced pauses
  case false =>
    change RunService.Unused e sig b k c at dev
    induction pauses with
    | nil => exact ⟨.zero _ _,src,dev,owner,roles,balanced,fun _ _ => Iff.rfl⟩
    | cons trip _ ih =>
      have now := src.sinceBoot hb path
      obtain ⟨own,later,files⟩ := resumedRegistry trip (at_prefix now) src owner roles balanced
      obtain ⟨tail,endUser,endDev,endOwner,endRoles,endFiles,code⟩ :=
        ih (trip.atUser src) (path.trans trip.detour.span) own later files (dev.nmi hb trip)
      have pair := trip.trip.detour (P := UserEdge w e sig b i)
        (.enter trip now src (.unused dev)) (.leave trip)
      exact ⟨pair.span.trans tail,endUser,endDev,endOwner,endRoles,endFiles,
        fun va u => (code va u).trans (src.resumeMapped trip va u)⟩

theorem AtUser.callAt (src : AtUser w sig k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c)
    (tables : TableFrame b c) (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (files : FsRun.Balanced c.cpu.external)
    (pauses : RunNmi.UserPauses i w e sig k c j (traceWith e sig b j))
    (req : RunNmi.Resumed i w e sig b j (traceWith e sig b j))
    (single : c.cpu.Debug_Single_Step_Trap_Detected = false)
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0x0f i)
    (b1 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 5 i) :
    let s := traceWith e sig b
    Span e sig (UserEdge w e sig b i) k c j (s j) ∧
      Transition w e sig b j (s j) i (s (j+1)) (obsWith e sig b j) ∧
      UserEdge w e sig b i j (s j) (s (j+1)) (obsWith e sig b j) ∧
      IssuedCall w e sig b j i 3 (BitVec.add c.cpu.RIP 2#64) ∧
      TableFrame b (s (j+1)) ∧
      (if up then RunService.Managed e sig b 0 (j+1) (s (j+1))
        else RunService.Unused e sig b (j+1) (s (j+1))) ∧
      Span e sig (RunEdge w e sig) 0 b (j+1) (s (j+1)) := by
  obtain ⟨history,_,device,own,later,_,bytes⟩ :=
    src.launchPauses hb path up dev owner roles files pauses
  have first := (bytes _ _).mpr b0
  have second := (bytes _ _).mpr b1
  rw [← pauses.rip] at first second
  obtain ⟨step,tick,issue⟩ := req.user.mappedSyscall req.boundary
    (req.canFetch (pauses.single single)) own later (launchBoundary up device) first second
  have after : BitVec.add (BitVec.add c.cpu.RIP 1#64) 1#64 = BitVec.add c.cpu.RIP 2#64 :=
    BitVec.add_assoc c.cpu.RIP 1#64 1#64
  rw [pauses.rip,after] at issue
  exact ⟨history,step,tick,issue,(tables.trans pauses.tables).trans
    (step.tables (at_prefix req.boundary)),step.launchDevice req.boundary req.user up device tick,
    req.boundary.inv.1.snoc step.edge step.run⟩

end Kernel.Proofs.Direct.UserRun
