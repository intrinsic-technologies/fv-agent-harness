import Kernel.Proofs.SysTransitionRejectRun
import Kernel.Proofs.SysTransitionFirst
import Kernel.Proofs.SysTransitionInvalidPlan
import Kernel.Proofs.NanoTimePickDriver
import Kernel.Proofs.SlotModelReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field fieldAddr field_load)
open Kernel.Proofs.Direct.SysTransition (returnFlags sanitize fetchedFlags)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr HeldBytes Parked successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j n t k l u t' : Nat} {b c d a : PlatformState} {i : Fin 16} {ip ret : Addr}

def pidValue (c : PlatformState) (i : Fin 16) : Addr :=
  (field c i lm.procPidOff).toBitVec.setWidth 64

structure PidQueued (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n t : Nat) (i : Fin 16) (ip : Addr)
    (k : Nat) (d : PlatformState) : Prop where
  number : regRax (traceWith e sig b j).cpu = 31
  issued : IssuedCall w e sig b j i n ip
  queued : Queued w e (traceWith e sig b) j i (pidValue (traceWith e sig b j) i) d
  covered : CoveredPrefix e sig b k
  managed : RunService.Managed e sig b t k d
  prior : UserRun.Prior sig k d
  tables : UserRun.TableFrame b d
  steps : Span e sig (DispatchStep w e sig) (j+1) (traceWith e sig b (j+1)) k d

theorem PidQueued.held (p : PidQueued w e sig b j n t i ip k d)
    {m : Ram} (fr : Frame (HeldBytes i) d.cpu.external m) :
    AnswerWords i (view (traceWith e sig b (j+1))) (pidValue (traceWith e sig b j) i) m :=
  Schedule.held_answer fr p.queued.answer.words

theorem PidQueued.next (p : PidQueued w e sig b j n t i ip k d)
    (hb : Booted pin w e b) (run : field (traceWith e sig b j) (successor i) lm.procStateOff = 1) :
    Resume.PlanCost e sig (KernelChecked w e sig) 38 k d (fun u a =>
      CoveredPrefix e sig b u ∧ RunService.Managed e sig b t u a ∧
      UserRun.Prior sig u a ∧ UserRun.TableFrame b a ∧
      SlotModel.Selected w e i a ∧ Kept d a ∧ DataKept d a ∧
      Schedule.NextSelection i (view d) (view a) ∧
      (∀ v, Schedule.Preserved v d.cpu.external a.cpu.external) ∧
      AnswerWords i (view (traceWith e sig b (j+1))) (pidValue (traceWith e sig b j) i)
        a.cpu.external) := by
  have cur : Schedule.current d.cpu.external = (slotNum i).setWidth 32 := by
    rw [Schedule.current,current_load,p.queued.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  have runnable : memLoad d.cpu.external (fieldAddr (successor i) 688) 32 = 1 :=
    (field_load d (successor i) (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec ((p.queued.state (successor i)).trans run))
  have plan := Schedule.next_plan_driver (sig := sig) (k := k) p.issued.env p.queued.selected
    p.queued.answer.toAtSchedule cur runnable
  apply plan.history.weaken
  rintro u a ⟨path,_,sel,kept,data,pick,fr,outside⟩
  obtain ⟨cov,_,_⟩ := path.traced p.managed.actual p.covered
  have owner := Schedule.scan_managed p.managed hb p.covered path outside
  exact ⟨cov,owner,path.fold (UserRun.Prior sig) p.prior (fun _ _ _ _ _ _ step => .kernel step),
    path.fold (fun _ x => UserRun.TableFrame b x) p.tables
      (fun _ _ _ _ prev _ step => prev.trans (.kernel step)),
    sel,kept,data,pick,fr,p.held (fr i).held⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
