import Kernel.Proofs.SysTransitionService
import Kernel.Proofs.TrapLandingPriority
import Kernel.Proofs.RunServiceCall
import Kernel.Proofs.SysTransitionTrace
import Kernel.Proofs.SlotModelUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k h j n l : Nat} {i : Fin 16} {ip : Addr}
variable {b c d x y : PlatformState} {o : StepObs}

theorem Physical.root (a : Physical w e sig k x y o) : y.cpu.CR3 = x.cpu.CR3 :=
  a.passage.root

theorem Physical.descriptors (a : Physical w e sig k x y o) : UserRun.TableFrame x y := by
  rcases a with p | ⟨_,_,db,_,eq⟩
  · exact p.step.descriptors
  have keep := db.tables
  dsimp only at keep
  rw [eq] at keep
  exact keep

theorem Physical.mxcsr (a : Physical w e sig k x y o) : y.cpu.MXCSR = x.cpu.MXCSR := by
  rcases a with p | ⟨_,_,_,_,eq⟩
  · exact p.mxcsr
  rw [← (show (complete e (raiseSignal (sig k) x)
    (UserFault.debugResult e (raiseSignal (sig k) x))).1 = y from congrArg Prod.fst eq)]
  exact raised_mxcsr x (sig k)

theorem Physical.prior (a : Physical w e sig k x y o) (old : UserRun.Prior sig k x) :
    UserRun.Prior sig (k+1) y := by
  rcases a with p | ⟨_,_,_,_,eq⟩
  · exact p.step.prior old
  have q := old.debug e
  dsimp only at q
  rw [eq] at q
  exact q

theorem Physical.device (a : Physical w e sig k x y o) :
    o.mmioWrites = [] ∧ RunService.CpuDma e sig k x := by
  rcases a with p | ⟨_,_,db,pre,eq⟩
  · exact ⟨p.step.live.quiet.2.2,.debug p.step⟩
  have empty := UserRun.mmio_empty (e := e) db.landing.1.world pre.ready.events db.retirement.writes
  rw [eq] at empty
  exact ⟨empty,.user db.retirement⟩

theorem Physical.marked (path : Span e sig (Physical w e sig) k x j y)
    (start : RunService.Marked e sig b h k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) : RunService.Marked e sig b h j y := by
  have keep := path.fold (fun _ z => Frame Inputs x.cpu.external z.cpu.external)
    (Frame.refl _) fun _ _ _ _ f _ a => f.trans a.passage.inputs
  apply start.through hb cov path fun a =>
    ⟨a.priv.1,a.device.1,a.device.2,SysTransition.DispatchStep.registers (.inl a)⟩
  · exact keep.mono fun _ hp => RunService.counter_input hp
  · exact fun down => (MacLog.flag_frame
      (fun u => keep _ (.inl (.inl (MacLog.flag_bss u))))).trans down

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
