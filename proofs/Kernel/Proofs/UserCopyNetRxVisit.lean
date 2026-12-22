import Kernel.Proofs.UserCopyNetSite
import Kernel.Proofs.UserCopyNetRouteScheduled
import Kernel.Proofs.UserCopySites
import Kernel.Proofs.HighCopyIngressNetRxRoutePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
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

abbrev RxMarkedCopy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (b : PlatformState) (va cap : Addr) :=
  CopyRoute.HighCert.Marked (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) w e sig b
    (RxReading e sig base h pkt live b) (RxEntry pkt va cap (view b))

theorem rxBookedHeadCopy (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (active : Reading e sig base h pkt live k b)
    (start : RxStart pkt va cap (view b)) (layout : Direct.UserMap.LayoutWords b.cpu.external) :
    Resume.PlanCost e sig (RxMarkedCopy w e sig base h pkt live b va cap) 9 k b
      (RxCall w e sig base h pkt live b va cap) := by
  have fit := (packet_at active).fits
  have path : CopyRoute.HighCert.Checked w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external)
      False 9 (view b) (RxEntry pkt va cap (view b)) :=
    .ofDirect (CopyRoute.HighCert.rxEnter start layout (by omega))
  apply (path.follow (A := RxEntry pkt va cap (view b)) (i := k) handler ready state
    (.refl b) (.refl b) False.elim (.refl _) (.refl _) (.rx ready.world)
    (rxMarkedPolicy active) ⟨⟨active,.refl _⟩,fun _ hp => hp⟩ (fun _ e => e.skip)).weaken
  rintro i c ⟨⟨⟨now,held⟩,backing⟩,result⟩
  exact ⟨now,held,backing,result⟩

theorem RxCall.bookedFrameCopy (call : RxCall w e sig base h pkt live b va cap u a)
    (handler : KernelHandler w e sig)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (copy : ∀ {y}, RxEntry pkt va cap (view b) y →
      CopyRoute.HighCert.Checked w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) True n y
        (RxResult pkt va cap y)) :
    Resume.PlanCost e sig (RxMarkedCopy w e sig base h pkt live b va cap) (n+4) u a
      (fun i c => RxResume w e sig base h pkt live k b va cap i c ∧
        Frame RxUnchanged b.cpu.external c.cpu.external) := by
  obtain ⟨ready,state,kept,data,y,entry,same,fr⟩ := call.result
  have path := CopyRoute.HighCert.rxBranch (x := view b) (copy entry)
  apply (path.follow (A := RxEntry pkt va cap (view b)) (i := u) handler ready state
    kept data (fun _ => entry) same fr (.rx ready.world)
    (rxMarkedPolicy active) ⟨⟨call.active,call.held⟩,call.backing⟩ (fun _ e => e.skip)).weaken
  rintro i c ⟨⟨⟨now,held⟩,present⟩,rdy,kernel,keep,dat,t,⟨z,post,branch⟩,rel,_⟩
  exact ⟨⟨(entry.repost post branch).actual rel,now,held,present,rdy,kernel,keep,dat,
    entry.data active tree post branch rel⟩,entry.copyFrame post branch rel⟩

theorem rxVisitBookedPlanCopy
    (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (active : Reading e sig base h pkt live k b)
    (start : RxStart pkt va cap (view b)) (layout : Direct.UserMap.LayoutWords b.cpu.external)
    (tree : UserState.Tree b.cpu.external 0) (back : UserRun.SlotBacked b.cpu.external 0) :
    ∃ n, Resume.PlanCost e sig
      (CopyGuard.WithSite e sig 0 (RxVisitBooked pkt va cap b.cpu.external w e sig)) (9+(n+4)) k b
      (fun i c => RxPost w e sig base h pkt live k b va cap i c ∧
        Frame RxUnchanged b.cpu.external c.cpu.external) := by
  obtain ⟨n,copy⟩ := CopyRoute.HighCert.rxCopy ready.world active tree back va cap
  have path : Resume.PlanCost e sig (RxMarkedCopy w e sig base h pkt live b va cap) (9+(n+4)) k b
      (fun i c => RxPost w e sig base h pkt live k b va cap i c ∧
        Frame RxUnchanged b.cpu.external c.cpu.external) := by
    refine (rxBookedHeadCopy handler ready state active start layout).history.bind ?_
    rintro u a ⟨pre,time,call⟩
    have tail := call.bookedFrameCopy handler active tree copy
    have cut := call.cut active tree (pre.map fun _ _ _ _ _ step => step.1) time
      ((tail.map fun _ _ _ _ _ step => step.1).weaken fun out => out.1)
    apply tail.history.weaken
    rintro i c ⟨span,bound,out,frame⟩
    exact ⟨⟨out,u,a,cut,by omega,span.map fun _ _ _ _ _ step => step.1⟩,frame⟩
  refine ⟨n,path.map ?_⟩
  intro i a c o _ mark
  have old := CopyRoute.HighCert.Marked.original mark
  refine ⟨⟨rxVisit (n := n) old.1 handler active tree (fun entry => (copy entry).route),old.2⟩,?_⟩
  by_cases hit : CopyRoute.entry a.cpu.RIP = true
  · obtain ⟨⟨⟨now,held⟩,backing⟩,result⟩ := mark.2.2.1 hit
    have call : RxCall w e sig base h pkt live b va cap i a := ⟨now,held,backing,result⟩
    exact call.site handler active tree back
  · have skip := CopyRoute.noEntry hit
    exact ⟨skip.1,.other skip.2⟩

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
