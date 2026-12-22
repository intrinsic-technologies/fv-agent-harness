import Kernel.Proofs.ProcessOutsideRejectScan
import Kernel.Proofs.ProcessOutsideRejectFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly.Slice (CheckedTick UserResources)
open SlotModel.SysTransition (CanResume badExitCost)
open ProcessSwitch (InvalidReply reclaimedScan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t : Nat} {i : Fin 16} {ret : Addr}

theorem Reject.invalid (p : AnswerRestore w e sig b i ret k x)
    (res : UserResources w x) (bad : ¬ CanResume i x.cpu.external) :
    Resume.PlanCost e sig (ScanLog.KernelTick Return.kept w e sig) 150 k x
      (fun l y => Span e sig (Schedule.Logged e sig (SlotModel.KernelChecked w e sig)) k x l y ∧
        RejectedExit w e sig b i ret k x l y) := by
  have cert := Return.badSelection p.start p.owner.current bad
  have count : badExitCost i (view x).ram = 150 := p.reply.rejectCost
  rw [count] at cert
  exact ReturnLog.invalidArrival p res Return.input (Return.filtered cert)

theorem Reject.ordinary (release : ProcRelease) (cleanup : Exec.Cleanup)
    (p : ParkLanding w e sig b i ret k x) (bad : InvalidReply i x)
    (le : k ≤ t) : RestartCut w e sig b k t := by
  have answer := p.saved bad.1
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  rcases throughPlan (Reject.invalid answer p.resources bad.2)
    (fun _ hit => Reject.update (Reject.kernelFrame p.boot.1 hit)) atX cov le
    with done | ⟨l,y,lo,lt,head,before,_,exit,ex⟩
  · exact .inl done
  have plan := Reject.sweep (l := l) (sig := sig) release cleanup p.boot ex.exit
    (.ofSlot ex.selected) ex.resources (CleanupTables.reject ex p.resources.tables) ex.root
  rcases throughPlan plan (fun _ hit => hit.2) ex.actual ex.covered (Nat.le_of_lt lt)
    with done | ⟨m,z,mid,mt,body,span,atZ,sweep⟩
  · exact .inl (head.trans done)
  have checked := before.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => (ReclaimTick.journal (i := i) (ReturnLog.journal hit)).checked
  have path := checked.trans (span.map fun _ _ _ _ _ hit => hit.1.checked)
  obtain ⟨_,_,h,s⟩ := Reject.ordinarySweep p.boot ex sweep path
  rcases throughPlan (Reject.recover s answer p.resources exit ex h)
    (fun _ hit => metadata (hit.2.1.mono fun _ hp => .inl (.inl (.inl hp)))) atZ (span.traced ex.actual ex.covered).1 (Nat.le_of_lt mt)
    with done | ⟨q,d,last,qt,tail,_,_,out,_⟩
  · exact .inl ((head.trans body).trans done)
  exact .inr ⟨q,d,by omega,qt,(head.trans body).trans tail,reclaimedScan answer out,out.pick.start⟩

theorem rejectCuts (release : ProcRelease) (cleanup : Exec.Cleanup) : RejectCuts := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ p bad _ le _
    exact Reject.ordinary release cleanup p bad le
  intro _ _ _ _ _ _ _ _ _ _ _ p h allowed run bad cov le _
  exact Reject.fault release cleanup p h allowed run bad cov le

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
