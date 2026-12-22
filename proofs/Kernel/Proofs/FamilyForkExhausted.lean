import Kernel.Proofs.FamilyForkJournal
import Kernel.Proofs.FamilyForkBody
import Kernel.Proofs.FsSyscallAltered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF cell)
open SlotModel.SysTransition (trapWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k n : Nat}
  {s : TraceStates} {b a : PlatformState} {p : Fin 16} {ip : Addr} {x : View} {Q : View → Prop}

abbrev AStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  RunGuardCold.Altered.Step w e sig

omit [Kernel.Proofs.NetworkConfig] in
theorem roles_kept (q : Addr) (hq : RoleBytes q) : Kernel.Proofs.Registry.PC.Journal.kept q := .inl hq

abbrev FStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => SysTransition.History.Step w e sig t a c o ∨
    Kernel.Proofs.Registry.PC.Avoid.Step Kernel.Proofs.Registry.PC.Journal.kept w e sig t a c o

theorem FStep.altered {t : Nat} {a c : PlatformState} {o : StepObs} (h : FStep w e sig t a c o) :
    AStep w e sig t a c o :=
  h.elim RunGuardCold.Altered.Step.ofHistory fun s => RunGuardCold.Altered.Step.ofAvoid s roles_kept

theorem FStep.edge {t : Nat} {a c : PlatformState} {o : StepObs} (h : FStep w e sig t a c o) :
    FsRun.ChannelEdge a c :=
  h.elim SysTransition.History.Step.channel fun s => .of_frame s.2 (s.1.frame.mono fun _ hp => .inr hp)

structure ForkWithTrapWords (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (l : Nat) (d : PlatformState) : Prop
    extends ForkAt w e sig b j p l d where
  words : ∀ t, t < 22 → WordAt d.cpu.external (cell (procTF p) t)
    (trapWord (view (traceWith e sig b (j+1))).regs t)
  ordinary : UserAccess.OrdinaryData d.cpu

structure Exhausted (w : InitialWorld) (e : PlatformEnv) (p : Fin 16) (b d : PlatformState) : Prop where
  selected : Selected w e p d
  keep : Kept b d
  data : DataKept b d
  mxcsr : d.cpu.MXCSR = b.cpu.MXCSR
  schedule : SysTransition.AtSchedule (view d)
  memory : Frame Inputs (memStore (forkStack (view b).regs b.cpu.external)
    (SysTransition.raxCell p) (0xfffffffffffffff5 : Addr)) d.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
