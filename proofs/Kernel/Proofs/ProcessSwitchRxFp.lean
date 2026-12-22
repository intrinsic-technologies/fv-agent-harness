import Kernel.Proofs.ProcessSwitchRxFpBar
import Kernel.Proofs.ProcessSwitchImageNetRx
import Kernel.Proofs.ProcessSwitchScheduleFp
import Kernel.Proofs.ServiceNoFileTimeSimdPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k : Nat} {o : StepObs}

private theorem rxLoadSimd (s : RxLoadTick w e sig b k a c o) : Simd a c := by
  rcases s.site with pause | ⟨pc,op,read⟩
  · exact .ofVectorFp pause.slot.vectorFp
  have witness : SlotModel.HighCert.TrapWitness (fun _ => True) (fun _ _ => False)
      w e sig k a c o (view a) pc op :=
    ⟨read.ready,read.clear,.memory read.site (by
      intro q p v mem
      rw [read.none] at mem
      exact (List.not_mem_nil mem).elim),read.ip,.refl _,read.guard,read.bus⟩
  exact .ofVectorFp witness.vectorFp

private theorem rxSiteSimd (s : RxSite w e sig b j k a c o) : Simd a c := by
  rcases s with pre | leaf | load | ⟨_,_,_,_,_,_,filter⟩ |
    ⟨_,_,_,_,_,_,copy⟩ | sq | ⟨_,_,_,bell⟩
  · exact prefixSimd pre
  · exact leaf.1.1.kernel.simd
  · exact rxLoadSimd load
  · exact filter.checked.kernel.simd
  · exact copy.secure.1.kernel.simd
  · exact sq.secure.kernel.simd
  exact bell.kernel.simd

theorem rxApproach {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n l : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 0 (traceWith e sig b j) a := by
  have src := entry.src.user
  have svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j :=
    ⟨(src.system.roles.boot 0 (.inl src.runnable) (by decide)).1,src.cpu.ready.slot.active,
      src.current⟩
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,h,_,managed⟩ := queue.1 up
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ := rxAnswerPlanGuard (handlerEntry entry) call svc nr
    (rxCallCutOfEntry ent call res)
  obtain ⟨m,a,lo,hi,path,_,_,_,ready⟩ :=
    byUser plan (fun step => step.1.1.priv) rfl entry.here.covered lt user
  refine ⟨m,a,by omega,hi,approachAnswer ready,.inl ⟨ready.waitingScan.owner,?_⟩⟩
  exact path.fold (fun _ x => Simd (traceWith e sig b j) x) (callSimd call)
    fun _ _ _ _ prev _ hit => prev.trans (rxSiteSimd (RxCallTick.site hit.1.1.tick))

end Kernel.Proofs.Direct.ProcessSwitch
