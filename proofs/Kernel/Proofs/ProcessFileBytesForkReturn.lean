import Kernel.Proofs.ProcessFileBytesRetry
import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessOutsideForkDriver
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.FamilyForkSuccessPeers
import Kernel.Proofs.ProcessRunLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem fullWithPeers {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 22)
    (can : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procCanForkOff ≠ 0)
    (limit : SlotModel.ProcessRun.pidFull (traceWith e sig b j).cpu.external) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Stopped w e sig b j i) := by
  have cert : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Save.Safe.Proof 203 (view a) (Answer i (view a) 0xfffffffffffffff5) := by
    intro k a src
    apply Route.forkFullAnswer src.origin nr can
    unfold SlotModel.ProcessRun.pidFull at *
    have eq : memLoad (view a).ram 0x20d1f4 32 =
        memLoad (traceWith e sig b j).cpu.external 0x20d1f4 32 :=
      src.frame.load (n := 32) (by direct_bounds)
    rw [eq]
    exact limit
  obtain ⟨m,sz,plan⟩ :=
    Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedPidAnswer
      call fun src =>
        Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedAnswerPlan
          src call.env ((cert src).mono Save.sub)
  refine (plan.toPrefix.map (Q := FileTick) ?_).weaken ?_
  · rintro k a c o _ (early|later)
    · exact fileTickOfPid ent.here.boot.1 (.inl early.1.1)
        ((Driver.Framed.entryFrame early).mono fun _ hp => Save.Words.input _ (.inr hp))
    exact fileTickOfPid ent.here.boot.1 (.inr later.1.1.1) (later.2.1.mono fun _ hp => .inr hp)
  rintro l d ⟨path,lo,_,_,out⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call ent.here.boot ent.src.user chk ent.src.registered path
  have post : RunGuardCold.AnswerPost w e sig b j i 0xfffffffffffffff5 m l d :=
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path ent.src.user.system.fixed⟩,
      svc.registration,History.queuedPeer ent.src.peers out.queued⟩
  exact ⟨⟨_,RunGuardCold.refusedReady ent.here ent.src call (by omega) post⟩,
    fun _ ne => (History.queuedHeld out.queued ne).mono fun _ hp => hp.held⟩

end Kernel.Proofs.Direct.ProcessOutside.Fork

namespace Kernel.Proofs.Direct.ProcessFileBytes
open ProcessSwitch (IssueBytes approachAnswer)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f a d : PlatformState} {i c : Fin 16} {j k n l : Nat} {ip : Addr} {o : StepObs}

theorem resumeBlocked (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (stop : Assembly.Slice.AnswerStop w e sig b j i k d)
    (actual : traceWith e sig b k = d)
    (cov : CoveredPrefix e sig b l) (lo : j < k) (hi : k ≤ l)
    (adj : Adjacent (traceWith e sig b) j l)
    (peers : ∀ v, v ≠ i → Blocked d v →
      Frame (IssueBytes v) (traceWith e sig b j).cpu.external d.cpu.external) :
    Backward (traceWith e sig b) k l := by
  obtain ⟨_,ready⟩ := stop
  have old := history ready.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl
  have scan : AtScan w e sig b k d := by
    apply old.peers ent lo hi adj
    intro p blocked
    have ne : p ≠ i := by
      rintro rfl
      exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
    exact ⟨ne,peers p ne blocked⟩
  have tail := (schedule cov adj.later (approachAnswer ready) scan hi
    (fun t kt tj => adj.quiet t (Nat.lt_of_lt_of_le lo kt) tj)).1
  exact (tail (by rw [actual]; exact ready.resources.tables.boot.fs)).2

theorem Fork.childRunnable {rs : Regs} {pid : BitVec 32}
    (ready : RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i
      (pid.setWidth 64) k d)
    (live : SlotModel.ProcessRun.ForkLive w rs i c (view f) (view d)) :
    SlotModel.Schedule.stateWord d.cpu.external c = 1 := by
  by_cases ok : Direct.UserImage.acceptable (SlotModel.ProcessRun.copyRam f.cpu.external) i c
  · exact (live.installed ok).2.1
  obtain ⟨_,words⟩ := ready.words
  have failed : memLoad d.cpu.external (SlotModel.SysTransition.raxCell i) 64 =
      Direct.UserImage.noMem := (live.denied ok).1
  rw [SlotModel.SysTransition.rax_field] at failed
  have eq := congrArg BitVec.toNat (words.result.read.symm.trans failed)
  rw [BitVec.toNat_setWidth] at eq
  change pid.toNat % 2^64 = 0xfffffffffffffff4 at eq
  have := pid.isLt
  rw [Nat.mod_eq_of_lt (by omega : pid.toNat < 2^64)] at eq
  omega

end Kernel.Proofs.Direct.ProcessFileBytes
