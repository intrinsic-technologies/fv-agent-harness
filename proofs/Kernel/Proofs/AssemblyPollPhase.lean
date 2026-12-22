import Kernel.Proofs.AssemblySampled
import Kernel.Proofs.SysTransitionRequest
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.AssemblyPhysicalSeek
import Kernel.Proofs.ScheduleRunParkSwitchGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRun.Ready (PhaseEdge phaseOp operand)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {j k h nr : Nat} {H : Invariant}

def LowSample (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => SlotModel.Trap.Interruption w e sig k a c o ∨
    ∃ pc op, SlotModel.NetRun.Sampled w e sig pc op k a c o ∧ LowRead op

omit [Kernel.Proofs.NetworkConfig] in
theorem phaseLow (h : Nat) : LowRead (phaseOp h) :=
  LowRead.probe (bits := 32) (operand h)

theorem phaseSample (s : PhaseEdge w e sig k a c o) : LowSample w e sig k a c o := by
  rcases s with pause | ⟨i,hit⟩
  · exact .inl pause
  · exact .inr ⟨_,_,hit,phaseLow i⟩

theorem LowSample.frame (hw : valid w) (s : LowSample w e sig k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  have fr : Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
    rcases s with pause | ⟨_,_,hit,_⟩
    · exact pause.stable
    · exact hit.frame
  exact fr.mono fun _ hp => Inputs.stable hw hp.input

theorem LowSample.guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (s : LowSample w e sig k a c o) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a)) := by
  rcases s with pause | ⟨_,_,hit,low⟩
  · exact RunGuardCold.parkTrapGuard hb atK edge (.inl pause)
  · exact sampledGuard hb atK hit low

theorem LowSample.rows (hw : valid w)
    (s : LowSample w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o) :
    SlotModel.SysTransition.RowsAt e sig b k := by
  have stable (q : Addr) (row : BootRows q) : Resume.StableByte w q := by
    have := row.bounds
    exact Inputs.stable hw (Registry.PC.Journal.kept_input (.inr (.inr ⟨by omega,by omega⟩)))
  rcases s with pause | ⟨_,_,hit,_⟩
  · refine SlotModel.SysTransition.RowsAt.frame (pause.stable.mono stable) ?_
    rintro p ⟨_,pc,_,next⟩
    exact ProcessPipeCall.pauseNotStore pause (.inl ⟨pc,next⟩)
  refine SlotModel.SysTransition.RowsAt.frame (hit.frame.mono stable) ?_
  rintro p ⟨_,pc,ptr,_⟩
  obtain ⟨q,v,mem,_⟩ := SlotModel.SysTransition.head_logged (p := p)
    hit.ready.toReady hit.clear pc ptr
  rw [hit.stores] at mem
  contradiction

theorem LowSample.effects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : LowSample w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k := by
  have guard := s.guard hb rfl edge
  have fr := s.frame hb.1
  have access : PassiveAccess e sig b k :=
    .inr (.inr ⟨kernel_gap priv,fun _ => guard.1⟩)
  refine ⟨⟨fun _ hit => (pc hit).elim,access,guard.2,?_,s.rows hb.1⟩,?_,?_,?_,extra⟩
  · exact fr.mono fun _ hp => .inr (.inr (.inr hp))
  · exact fr.mono fun _ hp => .inr (.inr (.inl hp))
  · exact fr.mono fun _ hp => .inl (.inr hp)
  · exact fr.mono fun _ hp => .inr (.inl hp)

theorem phaseEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : PhaseEdge w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k :=
  (phaseSample s).effects hb edge s.priv.1 pc extra

end Kernel.Proofs.Direct.NetRun.DenialVisit
