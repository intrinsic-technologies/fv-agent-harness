import Kernel.Proofs.HighCopyIngressNetRxMac

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.NetRun (BudgetBytes Calibrated ClockCut PidRun)
open Direct.NetRun.DenialVisit (VisitUserCut PhysicalEntry VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {o : StepObs} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem RxWords.roles (s : RxWords a c) :
    Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external :=
  s.frame.mono fun _ hp => .inl (.inr hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem RxWords.counter (s : RxWords a c) :
    Frame (Window 0x20d1f4 4) a.cpu.external c.cpu.external :=
  s.frame.mono fun _ hp => .inr (.inl hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem RxWords.admin (s : RxWords a c) :
    Frame (fun p => BudgetBytes p ∨ Window 0x62a9e0 2 p) a.cpu.external c.cpu.external :=
  s.frame.mono fun _ hp => .inr (.inr (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem RxWords.calibrated (s : RxWords a c) (old : Calibrated e sig b k a) :
    Calibrated e sig b (k+1) c :=
  old.frame (Nat.le_succ k) (s.frame.mono fun _ hp => .inr (.inr (.inl hp)))

theorem RxWords.pid (s : RxWords (traceWith e sig b k) (traceWith e sig b (k+1)))
    (old : PidRun (traceWith e sig b) k) : PidRun (traceWith e sig b) (k+1) :=
  old.frame s.roles s.counter

theorem RxCallTick.preserve (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (tick : RxCallTick w e sig b j k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (run : Schedule.stateWord (traceWith e sig b k).cpu.external 0 = 1)
    (old : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have s := RxCallTick.words hb.1 tick
  have mid : ¬ VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := by
    rintro (user | ⟨i,eq,user⟩)
    · rw [s.priv.2] at user
      contradiction
    · have same := Nat.succ.inj eq
      subst i
      rw [s.priv.1] at user
      contradiction
  refine ⟨s.calibrated old.calibrated,old.family.frame s.roles s.counter,?_,
    fun hit => (mid hit).elim,?_⟩
  · intro parked
    exact (parked 0 ((Kill.role_words s.roles 0).1.trans run)).elim
  intro up
  have flag := RxCallTick.flag hb edge tick
  obtain ⟨ring,mac,_⟩ := old.posted (fun down => up (flag.trans down))
  have log := RxCallTick.before hb.1 tick
  exact ⟨ring.next (RxCallTick.device hb.1 edge tick).1,
    (mac.step hb.1 log.cpu log.protect log.skip.bytes).2,fun hit => (mid hit).elim⟩

structure RxCallState (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j k : Nat) (a : PlatformState) : Prop where
  request : Transport.request FsRun.lm pin (traceWith e sig b) j k 35
  run : Schedule.stateWord a.cpu.external 0 = 1
  pid : PidRun (traceWith e sig b) k
  visit : VisitInvariant w e sig b k a

theorem RxCallState.start (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35) :
    RxCallState w e sig b j (j+1) (traceWith e sig b (j+1)) := by
  have request := call.start.request svc
  rw [nr] at request
  refine ⟨request,?_,ent.pid,ent.current.2⟩
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external
      (traceWith e sig b (j+1)).cpu.external :=
    call.start.origin.guards.mono fun _ hp => .inr hp
  refine (Kill.role_words roles 0).1.trans ?_
  exact (ProcessRun.field_load _ 0 (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec call.start.origin.runnable)

theorem RxCallState.next (old : RxCallState w e sig b j k (traceWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (tick : RxCallTick w e sig b j k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    RxCallState w e sig b j (k+1) (traceWith e sig b (k+1)) := by
  have s := RxCallTick.words hb.1 tick
  exact ⟨s.request old.request,(Kill.role_words s.roles 0).1.trans old.run,
    s.pid old.pid,RxCallTick.preserve hb edge tick old.run old.visit⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
