import Kernel.Proofs.TrapLandingMemory
import Kernel.Proofs.UserRunLanding
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.SlotModelTrapState
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.MacLogState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k j : Nat} {a b c d z : PlatformState} {i : Fin 16} {v : Int}
variable {p : Addr} {x y : View} {o : StepObs}

theorem trap_data (h : Trap.Checked w e sig k b c o) : DataKept b c := by
  rcases h with irq | ⟨_,ret⟩
  · cases irq with
    | enter q => exact (dataEnter q.trip.enter q.prepared).2
    | leave q =>
      have s := (dataEnter q.trip.enter q.prepared).2
      exact ⟨q.ds.trans s.ds.symm,q.es.trans s.es.symm,q.fs.trans s.fs.symm,
        q.gs.trans s.gs.symm,q.debugctl.trans s.debugctl.symm⟩
  exact ret.data

theorem trap_prior (h : Trap.Checked w e sig k b c o) : UserRun.Prior sig (k+1) c := by
  rcases h with irq | ⟨_,ret⟩
  · cases irq with
    | enter q =>
      apply UserRun.Prior.clear
      unfold Resume.Pending
      rw [q.enter.cpu]
      intro bad
      change X86.Helpers.Asynchronous_Event_Type.No_Event = .NMI_Event at bad
      contradiction
    | leave q =>
      intro pending
      obtain ⟨j,_,lt,hit⟩ := q.consumes.2 pending
      exact ⟨j,lt,hit⟩
  exact UserRun.Prior.trap ret

theorem UserStep.prior (h : UserStep w e sig k b c o) : UserRun.Prior sig (k+1) c := by
  rcases h with q | ⟨_,_,q⟩ <;> exact trap_prior q

theorem Debug.Step.data (h : Debug.Step w e sig k b c o) : DataKept b c :=
  h.elim trap_data fun ⟨_,_,s⟩ => (DataKept.raise b _).trans s.data

theorem Debug.Step.prior (h : Debug.Step w e sig k b c o) (prior : UserRun.Prior sig k b) :
    UserRun.Prior sig (k+1) c :=
  h.elim trap_prior fun ⟨_,_,s⟩ => prior.next s.carries

theorem Debug.AtLstar.selected (h : Debug.AtLstar w e i c d z)
    (path : Span e sig (Debug.Step w e sig) k d j z) (mem : UserRun.UserMemory d.cpu.external)
    (off : UserInstr.BusLockOff c.cpu) : Selected w e i z :=
  ⟨h.ready,h.kernel,h.system,h.image,h.root,h.memory path mem,h.busOff off⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding
