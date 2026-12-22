import Kernel.Proofs.SlotModelMxcsr
import Kernel.Proofs.ScheduleRunStartupDetail
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

structure Record (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  control : RunControl b
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) b))
  roles : Frame Registry.roleBytes b.cpu.external c.cpu.external
  files : Frame Registry.fileBytes b.cpu.external c.cpu.external
  mxcsr : FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

def Recorded (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k b c o => P k b c o ∧ Record e sig k b c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {b c : PlatformState} {o : StepObs} {i : Fin 16} {P : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem Record.stable (hw : valid w) (ctl : RunControl b)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) b)))
    (fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) :
    Record e sig k b c o :=
  ⟨ctl,safe,fr.mono (fun _ hp => Inputs.stable hw (Registry.scheduler_inputs (.inr (.inl (.inl hp))))),
    fr.mono (fun _ hp => Inputs.stable hw (Registry.scheduler_inputs (.inr (.inl (.inr hp))))),mx⟩

theorem Record.pause (p : SlotModel.KernelInterruption w e sig k b c o) (ctl : RunControl b) :
    Record e sig k b c o := by
  have world : valid w := by
    cases p with
    | enter r => exact r.before.world
    | leave r => exact r.ready.world
  refine .stable world ctl ?_ p.stable (by rw [p.mxcsr]; exact id)
  cases p with
  | enter r => exact .enter r.trip.delivery
  | leave r => exact .leave r.trip.restore

theorem Record.ret (r : SlotModel.Retirement w e sig k b c o Form.ret) :
    Record e sig k b c o := by
  refine .stable r.before.world ⟨fun _ => r.site.bytes.1,r.before.masked⟩ ?_ (ret_stable r) ?_
  · obtain ⟨_,issue,_⟩ := r.bus
    rw [issue.log]
    exact .nil
  · rw [r.mxcsrOf (fun _ => rfl)]
    exact id

theorem Record.write (h : Control w e sig k b c o) (loc : inText b.cpu.RIP)
    (mx : c.cpu.MXCSR = b.cpu.MXCSR) : Record e sig k b c o := by
  refine .stable h.ready.world ⟨fun _ => loc,h.ready.masked⟩ ?_
    (h.frame.mono fun _ hp => hp.2) (by rw [mx]; exact id)
  rw [h.stores]
  exact .nil

theorem Record.restore (h : SlotModel.Ready w e b) (pc : b.cpu.RIP = 0x2074c0)
    (r : FxState.RestoreLive w e sig k b c o i)
    (fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external) :
    Record e sig k b c o := by
  refine .stable h.world ⟨fun _ => pc.symm ▸ FxState.restore_code.1,h.masked⟩ ?_ fr (fun _ => r.valid)
  rw [r.stores]
  exact .nil

omit [Kernel.Proofs.NetworkConfig] in
theorem Recorded.mxcsr (path : Span e sig (Recorded e sig P) k b l c)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR :=
  path.fold (fun _ t => FxState.ValidMXCSR t.cpu.MXCSR) mx
    fun _ _ _ _ old _ step => step.2.mxcsr old

abbrev StartLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Recorded e sig (StartDetail w e sig)

theorem StartLog.pause (p : SlotModel.KernelInterruption w e sig k b c o) (ctl : RunControl b) :
    StartLog w e sig k b c o :=
  ⟨.kernel (.inl p),.pause p ctl⟩

theorem StartLog.ret (r : SlotModel.Retirement w e sig k b c o Form.ret) :
    StartLog w e sig k b c o :=
  ⟨.kernel (.inr ⟨_,r⟩),.ret r⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem unrecord {n : Nat} {R : Resume.Post}
    (p : Resume.PlanCost e sig (Registry.PC.protect (Recorded e sig P)) n k b R) :
    Resume.PlanCost e sig (Registry.PC.protect P) n k b R :=
  p.map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩

end Kernel.Proofs.Direct.Schedule
