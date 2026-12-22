import Kernel.Proofs.VisitTxSendIdle
import Kernel.Proofs.HighCopyIngressNetRxMask
import Kernel.Proofs.SysCallAdminXStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NanoTime.Sys (clockBytes)
open Direct.NetRun.DenialVisit
open Direct.NetRun.DeferredTx (Retained)
open Direct.SlotModel.SysTransition (request_next)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k : Nat} {o : StepObs}

def FlagStore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => SlotModel.KernelChecked w e sig k a c o ∧ a.cpu.RIP = 0x209426 ∧
    storesAt e (raiseSignal (sig k) a) = (Write.store 0x62a9d8 0#32).journal ∧ RunControl a

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => RxLeaf w e sig k a c o ∨ FlagStore w e sig k a c o ∨
    ∃ h k0, Direct.SlotModel.NetRun.Admin.X.Low.AdminTickS w e sig h k0 k a c o

theorem preserveOff (s : KeptVisit (traceWith e sig b k) (traceWith e sig b (k+1)))
    (run : Schedule.stateWord (traceWith e sig b k).cpu.external 0 = 1)
    (off : Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)))
    (old : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have mid : ¬ VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := by
    rintro (user | ⟨i,eq,user⟩)
    · rw [s.priv.2] at user
      contradiction
    · have same := Nat.succ.inj eq
      subst i
      rw [s.priv.1] at user
      contradiction
  refine ⟨old.calibrated.frame (Nat.le_succ _) s.clock,old.family.frame s.roles s.counter,?_,
    fun hit => (mid hit).elim,fun up => (up off).elim⟩
  intro parked
  exact (parked 0 ((Kill.role_words s.roles 0).1.trans run)).elim

theorem advanceOff (cur : LiveCall w e sig b j k a) (edge : Edge e sig k a c o)
    (s : KeptVisit a c) (off : Tx.nicOffline FsRun.lm c)
    (strong : Assembly.Slice.StrongTick w e sig b k a c o)
    (guard : Direct.NetRun.GuardStep w e sig b k)
    (retain : Retained w (traceWith e sig b) (obsWith e sig b) k →
      Retained w (traceWith e sig b) (obsWith e sig b) (k+1)) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c := by
  have actual := cur.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.cut.covered
  subst a c o
  have move := preserveOff (w := w) s cur.run off
  have tick : PhysicalTick VisitInvariant w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) :=
    ⟨s.priv.1,⟨strong,guard⟩,(move cur.visit).calibrated.cut,fun old => old.frame s.roles s.counter,
      fun old => ⟨retain old.1,move old.2⟩⟩
  exact ⟨tick,cur.cut.advanceSeen cur.seen ((Span.zero _ _).snoc edge tick),
    request_next cur.request s.guards s.root s.priv.2,(Kill.role_words s.roles 0).1.trans cur.run,
    cur.memory.frame (strong.1.1.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
