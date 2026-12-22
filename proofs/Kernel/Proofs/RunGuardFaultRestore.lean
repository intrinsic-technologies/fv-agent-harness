import Kernel.Proofs.UserFaultSurvivorRestorePoint
import Kernel.Proofs.RunGuardFaultRejectFacts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (AtBadExit badExitCost)
open SlotModel.FaultDispatch (RestorePoint Context)
open SlotModel.FaultDispatch.PrepCleanup (RichStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g : PlatformState} {v : Fin 16} {ret : Addr} {k l m : Nat}

theorem RestorePoint.facts (p : RestorePoint w e sig b k x v ret l f)
    (scan : WaitingScan w e sig b k x none ret) : RestoreFacts w e sig b l f := by
  obtain ⟨_,_,_,_,_,_,_,fx,_,start,_,sw,_,publish,_⟩ := p.reached.history
  exact scan.restoreFacts p.checked p.bound fx start sw publish p.reached.loaded.frame
    p.reached.loaded.ctx.ready.present p.reached.memory

theorem RestorePoint.failure (p : RestorePoint w e sig b k x v ret l f)
    (scan : WaitingScan w e sig b k x none ret) (run : stateWord x.cpu.external v = 1)
    (path : Span e sig (RichStep w e sig) l f m g)
    (bound : l + badExitCost v f.cpu.external ≤ m) (ctx : Context w e g)
    (root : g.cpu.CR3 = c6iMetalLayout.slotPml4 v) (keep : SlotModel.Kept f g)
    (data : SlotModel.DataKept f g)
    (out : ∃ y, AtBadExit v ret (view f) y ∧ SlotModel.Trap.Matches y (view g)) :
    TrapFailure w e sig b x v ret l f m g :=
  ⟨RestorePoint.facts p scan,⟨_,p.reached.loaded⟩,run,p.prior,path,bound,ctx,root,keep,data,out⟩

end Kernel.Proofs.Direct.RunGuardCold
