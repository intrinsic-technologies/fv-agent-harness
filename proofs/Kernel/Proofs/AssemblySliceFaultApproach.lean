import Kernel.Proofs.ScheduleRunRetryRoot

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (root)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base a : PlatformState} {k first n : Nat} {idle flag : Bool}
  {ret : Addr} {x y : View}

def RetryApproach (idle : Bool) (first n : Nat) (ret : Addr) (flag : Bool) (y : View) : Prop :=
  if flag then RetryRoot idle first n ret y else RetryDecision idle first n ret false y

theorem RetryApproach.matched (h : RetryApproach idle first n ret flag x) (mt : Matches x y) :
    RetryApproach idle first n ret flag y := by
  cases flag
  · exact RetryDecision.matched h mt
  · exact RetryRoot.matched h mt

theorem retryApproachCert (h : RetryAt first n (scanBP idle) x)
    (sp : x.regs[4] = scanTop idle) (s : ScanWords idle first ret x.ram)
    (test : switchRetry x.ram (roundSlot first n) = flag)
    (service : flag = true → memLoad x.ram (fieldAddr 0 728) 64 = root (some 0)) :
    Registry.PC.Journal.Cert (8 + if flag then 2 else 0) x (fun z =>
      RetryApproach idle first n ret flag z ∧ Frame (RetryOutside idle) x.ram z.ram) := by
  refine Registry.PC.Journal.Cert.bind (m := if flag then 2 else 0) (retry_decide h sp s) ?_
  rintro y ⟨decision,fr⟩
  rw [test] at decision
  cases flag with
  | false => exact Registry.PC.Journal.Cert.done ⟨decision,fr⟩
  | true =>
    have word := (fr.load (n := 64) (RetryOutside.root idle)).trans (service rfl)
    apply Registry.PC.Journal.Cert.weaken (retry_root decision word)
    rintro z ⟨entry,tail⟩
    exact ⟨entry,fr.trans tail⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
