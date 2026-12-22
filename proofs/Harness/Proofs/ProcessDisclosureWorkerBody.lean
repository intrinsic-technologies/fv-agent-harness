import Harness.Proofs.ProcessDisclosureWorker
import Harness.Proofs.ProcessDisclosureWorkerReturn
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.RunGuardFreshRead

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Checked.Execution (traceWith)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

structure WorkerBody (r : KernelRun) (u v : Nat) (sp ret : Addr) (a : PlatformState) : Prop where
  history : Span r.env r.signals (RunGuardCold.StrongParkTick r.world r.env r.signals r.initial)
    u a v (r.state v)
  secure : Span r.env r.signals (SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true 1) r.world r.env r.signals) u a v (r.state v)
  mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR (r.state v).cpu.MXCSR
  result : SlotModel.HighCert.TrapResult (fun _ => False) r.world r.env a
    (SysRead.Post 1 sp ret (view a)) (r.state v)

variable {r : KernelRun} {row : Row} {e : Event} {ip : Addr} {len j u v : Nat}
  {a x : PlatformState}

theorem WorkerBody.reply (body : WorkerBody r u v 0x123fee0 0x200cae a)
    (ent : PhysicalEntry LiveQueueVisits r.world r.env r.signals r.initial j 1)
    (call : IssuedCall r.world r.env r.signals r.initial j 1 len ip)
    (arrived : ProcessFiles.Arrived r.world r.env r.signals r.initial j 1 ip 0 u a)
    (run : ReadRun r row u v 0x123fee0 0x200cae) :
    RunGuardCold.Fresh.Replied r.world r.env r.signals r.initial j 1 ip v (r.state v) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,_,_,_,fresh,hd,mt⟩ := arrived
  exact RunGuardCold.Fresh.readFinish ent.src call pre src hist rd kc kp dk fresh hd mt
    (body.history.map fun _ _ _ _ _ s => .inr (.inr s))
    body.secure body.mx body.result run.code

theorem workerCallback {owner : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
    {first idx d t v : Nat} {x a : PlatformState}
    (h : RunGuardCold.ParkHandler r.world r.env r.signals r.initial owner ret idle first idx
      flag d x t a)
    (run : ReadRun r row t v (retrySp idle - 56) 0x20858a)
    (body : WorkerBody r t v (retrySp idle - 56) 0x20858a a) :
    RunGuardCold.ParkReturn r.world r.env r.signals r.initial owner ret idle flag
      0 t a 1 v (r.state v) := by
  have st := retrySp_cases idle
  have low := readLowFrame st body.result
  have high := readHighFrame st body.result
  exact RunGuardCold.ParkReturn.ofEffects h.facts
    (body.history.map fun _ _ _ _ _ hit => hit.1) run.order
    (readRetryReturn st h.facts.back body.result)
    (SlotModel.HighCert.TrapSecure.priorBlock body.secure h.facts.prior) body.mx
    (fun z _ => readPreserved low high z) (fun z => .inl (readState low z))
    (readEffects h.facts st body.secure body.result)
    (readOrigin h.facts body.result run.code fun p hp => high p (area_high hp))

theorem workerWake {owner : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
    {first idx d : Nat}
    (cov : r.Covered e.resume) (next : ProcessView.Next r.state 1 e.issue e.resume)
    (old : ProcessSwitch.SavedIssue r.world r.env r.signals r.initial e.issue
      (roundSlot first idx) ip (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] 2 x)
    (h : RunGuardCold.ParkHandler r.world r.env r.signals r.initial owner ret idle first idx
      flag d x u a)
    (prev : RunGuardCold.ParkPrefix first idx x.cpu.external)
    (slot : (1 : Fin 16) = roundSlot first idx)
    (before : e.issue < v) (vl : v < e.resume)
    (out : RunGuardCold.ParkReturn r.world r.env r.signals r.initial owner ret idle flag
      (procWord (roundSlot first idx) x.cpu.external 14) u a 1 v (r.state v))
    (block : (r.state v).cpu.GPR[0] ≠ kBlock) : Delivered r e v := by
  have waiting : ProcessSwitch.Waiting r.world r.env r.signals r.initial e.issue
      (roundSlot first idx) ip (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] 2 d x :=
    ⟨old,by rw [h.entry.facts.actual]; exact Frame.refl _⟩
  obtain ⟨z,_,land,frames,_⟩ := waiting.wakeChosen h prev out block (Nat.le_of_lt before)
    (Nat.le_of_lt vl) cov (by rw [← slot]; exact next)
  rw [← slot] at land frames
  exact Delivered.wake (r := r) (e := e) before vl out.facts.actual block land frames

end Harness.Proofs.ProcessDisclosure.Capture
