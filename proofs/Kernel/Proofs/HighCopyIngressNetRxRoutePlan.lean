import Kernel.Proofs.HighCopyIngressNetRxCopyFrame
import Kernel.Proofs.HighCopyIngressNetRxRouteScheduled
import Kernel.Proofs.HighCopyRoutePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf Kernel.Spec.PageTable
open Direct.HighCopy (packet_at)
open Direct.RunService (Reading Held)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {pkt : RxCompletion} {va cap : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {base b a c : PlatformState} {h k i u n : Nat} {live : List RxCompletion}

abbrev RxBooked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (b : PlatformState) (va cap : Addr) :=
  RxRoute.HighCert.Marked (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) w e sig b
    (RxReading e sig base h pkt live b) (RxEntry pkt va cap (view b))

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEntry.skip {x y : View} (entry : RxEntry pkt va cap x y) :
    y.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  rw [entry.request.pc]
  decide

theorem rxBookedHead (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (active : Reading e sig base h pkt live k b)
    (start : RxStart pkt va cap (view b)) (layout : Direct.UserMap.LayoutWords b.cpu.external) :
    Resume.PlanCost e sig (RxBooked w e sig base h pkt live b va cap) 9 k b
      (RxCall w e sig base h pkt live b va cap) := by
  have fit := (packet_at active).fits
  have path : RxRoute.HighCert.Checked w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external)
      False 9 (view b) (RxEntry pkt va cap (view b)) :=
    .ofDirect (RxRoute.HighCert.rxEnter start layout (by omega))
  apply (path.follow (A := RxEntry pkt va cap (view b)) (i := k) handler ready state
    (.refl b) (.refl b) False.elim (.refl _) (.refl _) (.rx ready.world)
    (rxMarkedPolicy active) ⟨⟨active,.refl _⟩,fun _ hp => hp⟩ (fun _ e => e.skip)).weaken
  rintro i c ⟨⟨⟨now,held⟩,backing⟩,result⟩
  exact ⟨now,held,backing,result⟩

theorem RxCall.bookedFrame (call : RxCall w e sig base h pkt live b va cap u a)
    (handler : KernelHandler w e sig)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (copy : ∀ {y}, RxEntry pkt va cap (view b) y →
      RxRoute.HighCert.Checked w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) True n y
        (RxResult pkt va cap y)) :
    Resume.PlanCost e sig (RxBooked w e sig base h pkt live b va cap) (n+4) u a
      (fun i c => RxResume w e sig base h pkt live k b va cap i c ∧
        Frame RxUnchanged b.cpu.external c.cpu.external) := by
  obtain ⟨ready,state,kept,data,y,entry,same,fr⟩ := call.result
  have path := RxRoute.HighCert.rxBranch (x := view b) (copy entry)
  apply (path.follow (A := RxEntry pkt va cap (view b)) (i := u) handler ready state
    kept data (fun _ => entry) same fr (.rx ready.world)
    (rxMarkedPolicy active) ⟨⟨call.active,call.held⟩,call.backing⟩ (fun _ e => e.skip)).weaken
  rintro i c ⟨⟨⟨now,held⟩,present⟩,rdy,kernel,keep,dat,t,⟨z,post,branch⟩,rel,_⟩
  exact ⟨⟨(entry.repost post branch).actual rel,now,held,present,rdy,kernel,keep,dat,
    entry.data active tree post branch rel⟩,entry.copyFrame post branch rel⟩

def RxVisitBooked (pkt : RxCompletion) (va cap : Addr) (m : Ram) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i x y o => RxVisit pkt va cap m w e sig i x y o ∧
    Registry.PC.skip x ∧ y.cpu.MXCSR = x.cpu.MXCSR

theorem rxVisitBookedPlan (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (active : Reading e sig base h pkt live k b)
    (start : RxStart pkt va cap (view b)) (layout : Direct.UserMap.LayoutWords b.cpu.external)
    (tree : UserState.Tree b.cpu.external 0) (back : UserRun.SlotBacked b.cpu.external 0) :
    ∃ n, Resume.PlanCost e sig (RxVisitBooked pkt va cap b.cpu.external w e sig) (9+(n+4)) k b
      (fun i c => RxPost w e sig base h pkt live k b va cap i c ∧
        Frame RxUnchanged b.cpu.external c.cpu.external) := by
  obtain ⟨n,copy⟩ := RxRoute.HighCert.rxCopy ready.world active tree back va cap
  have path : Resume.PlanCost e sig (RxBooked w e sig base h pkt live b va cap) (9+(n+4)) k b
      (fun i c => RxPost w e sig base h pkt live k b va cap i c ∧
        Frame RxUnchanged b.cpu.external c.cpu.external) := by
    refine (rxBookedHead handler ready state active start layout).history.bind ?_
    rintro u a ⟨pre,time,call⟩
    have tail := call.bookedFrame handler active tree copy
    have cut := call.cut active tree (pre.map fun _ _ _ _ _ step => step.1.1) time
      ((tail.map fun _ _ _ _ _ step => step.1.1).weaken fun out => out.1)
    apply tail.history.weaken
    rintro i c ⟨span,bound,out,frame⟩
    exact ⟨⟨out,u,a,cut,by omega,span.map fun _ _ _ _ _ step => step.1.1⟩,frame⟩
  exact ⟨n,path.map fun _ _ _ _ _ mark =>
    ⟨rxVisit (n := n) mark.1 handler active tree (fun entry => (copy entry).route),mark.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
