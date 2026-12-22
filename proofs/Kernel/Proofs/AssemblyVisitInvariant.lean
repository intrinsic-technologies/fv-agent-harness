import Kernel.Proofs.AssemblyRxSeed
import Kernel.Proofs.AssemblyLeafPlan
import Kernel.Proofs.PrepMsrKillFamily
import Kernel.Proofs.AssemblyDormantFds
import Kernel.Proofs.FamilyVmRxCopyHistory
import Kernel.Proofs.HighCopyIngressNetRxConfig
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.AssemblyPhysicalFamily
import Kernel.Proofs.FamilyExecFresh
import Kernel.Proofs.ProcessRunExitWaiting
import Kernel.Proofs.AssemblyStrongExitData
import Kernel.Proofs.ScheduleRunParkBlocked
import Kernel.Proofs.RoleLoaderFaultFreshStrong
import Kernel.Proofs.RoleLoaderFaultFreshPeers
import Kernel.Proofs.UserFaultReentrySaved
import Kernel.Proofs.RunGuardFaultRejectNext
import Kernel.Proofs.UserFaultWaitingFacts
import Kernel.Proofs.FlowCertAssemblyResourceExit
import Kernel.Proofs.FamilyWait4Final
import Kernel.Proofs.FamilyVectorsPollNicCerts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunIngress.RxCopy (RingFrom RingTick)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.Kill (Family)
open SlotModel.NanoTime.Sys (clockBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {v : Fin 16} {P : Addr → Prop}

def ServiceOrigin (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  ∃ i z, Device w e sig b i z ∧ RunService.Registration e sig b i z ∧
    CoveredPrefix e sig b i ∧ Span e sig (RunService.GuardedCpu w e sig) i z k x

def NoRunnable (x : PlatformState) : Prop :=
  ∀ i, SlotModel.Schedule.stateWord x.cpu.external i ≠ 1

def VisitUserCut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  x.cpu.CPL = 3 ∨ ∃ i, k = i+1 ∧ (traceWith e sig b i).cpu.CPL = 3

structure VisitInvariant (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  calibrated : Calibrated e sig b k x
  family : Family x.cpu.external
  idle : NoRunnable x → ServiceOrigin w e sig b k x
  dormant : VisitUserCut e sig b k x → DormantFds x.cpu.external
  posted : ¬ Tx.nicOffline KernelLinkMap.pinned x →
    RunService.PostedRing e sig b k x ∧ EgressRun.Adopted w e sig b k ∧
      (VisitUserCut e sig b k x → Template x.cpu.external)

theorem VisitInvariant.online (h : VisitInvariant w e sig b k x)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned x) :
    RingFrom e sig b k x ∧ EgressRun.Adopted w e sig b k ∧
      (VisitUserCut e sig b k x → Template x.cpu.external) := by
  obtain ⟨ring,mac,config⟩ := h.posted up
  exact ⟨ring.ringFrom,mac,config⟩

theorem ServiceOrigin.interval (s : ServiceOrigin w e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (RunService.GuardedCpu w e sig) k x j y) :
    ∃ i z, RunService.ServiceInterval w e sig b i z j y := by
  obtain ⟨i,z,dev,reg,cv,prev⟩ := s
  exact ⟨i,z,dev.guardedInterval hb cv (prev.trans path) reg⟩

theorem VisitInvariant.ordinary (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : RunService.GuardedCpu w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (rest : NicAdmin.Mac.RestTick w e sig b k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (priv : (traceWith e sig b (k+1)).cpu.CPL = 0)
    (roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (clock : Frame clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (h : VisitInvariant w e sig b k (traceWith e sig b k)) :
    VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have mid : ¬ VisitUserCut e sig b (k+1) (traceWith e sig b (k+1)) := by
    rintro (user | ⟨i,eq,user⟩)
    · rw [priv] at user
      contradiction
    · have same := Nat.succ.inj eq
      subst i
      rw [cpu.priv] at user
      contradiction
  refine ⟨h.calibrated.frame (Nat.le_succ _) clock,h.family.frame roles pid,?_,
    fun hit => (mid hit).elim,?_⟩
  · intro parked
    have before : NoRunnable (traceWith e sig b k) := by
      intro i eq
      exact parked i ((SlotModel.Kill.role_words roles i).1.trans eq)
    obtain ⟨i,z,dev,reg,cv,path⟩ := h.idle before
    exact ⟨i,z,dev,reg,cv,path.snoc edge cpu⟩
  intro up
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  obtain ⟨ring,mac,_⟩ :=
    h.posted (fun off => up (cpu.offline edge dma off))
  refine ⟨ring.next (o := _) ⟨edge,.inl (cpu.cpu.preserves cpu.empty cpu.register)⟩,?_,?_⟩
  · rcases rest with ⟨s,_⟩ | s
    · exact (mac.step hb.1 s.cpu s.protect s.skip.bytes).2
    · exact (mac.step hb.1 s.cpu s.protect s.untouched).2
  · exact fun hit => (mid hit).elim

theorem Leaf.preserve (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : Leaf P w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    VisitInvariant w e sig b k (traceWith e sig b k) →
      VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨strong,cpu⟩ := Leaf.checked (b := b) hb.1 s
  have fr := s.1.1.frame
  exact VisitInvariant.ordinary hb edge cpu strong.1.2 s.1.1.kernel.priv.2
    (fr.mono Widen.roles) (fr.mono fun _ hp => .inr (.inr (.inl hp)))
    (fr.mono fun _ hp => .inr (.inr (.inr (.inl hp))))

theorem Leaf.visitEffects [ProtectsRows P] (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : Leaf P w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k :=
  Leaf.effects hb edge s (Leaf.preserve hb edge s)

end Kernel.Proofs.Direct.NetRun.DenialVisit
