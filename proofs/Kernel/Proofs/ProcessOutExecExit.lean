import Kernel.Proofs.ProcessOutExecExitEntry
import Kernel.Proofs.ProcessOutExecExitReap
import Kernel.Proofs.VisitExitQueueTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family (ExecLeafTick execLeafJournal)
open SlotModel.ProcessExit (exitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

theorem exitLeaf {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : Registry.PC.Avoid.OtherStep Leaf.kept w e sig k a c o) :
    ExecLeafTick w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,rx⟩ := h
  exact ⟨⟨log.mono (fun _ hp => .inl hp),skip⟩,rx⟩

theorem exitRow (release : ProcRelease) (cleanup : Cleanup) : Row (fun r => r = 25) := by
  intro w e sig b k i n ip last entry call nr cov lt
  have hb := entry.here.boot
  have raw : regRax (traceWith e sig b k).cpu = 25 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨_,_,head⟩ := exitEntry call raw
  rcases toPoint rfl entry.here.covered lt head.toPrefix
    (Preserves.of_step fun _ tick => metadata tick.2) with done | ⟨l,lo,hi,pre,h,disp⟩
  · exact .inl done
  have stop : Assembly.Slice.ExitStop w e sig b k i l (traceWith e sig b l) :=
    ⟨⟨entry.here,entry.src,entry.log,n,ip,h⟩,disp⟩
  obtain ⟨_,reap⟩ := exitReap release cleanup h hb entry.src
  rcases toPoint h.state h.covered (Nat.le_of_lt hi) reap.history.toPrefix
    (Preserves.of_step fun _ tick => tick.2) with done |
      ⟨s,ls,upper,mid,reapSpan,_,jj,c,t,z,relSpan,keepR,othersR,sub,path,unmap,out,
        scan,ready,kernel,keepS,dataS,pc,sp,mem⟩
  · exact .inl (pre.trans done)
  have code := exitEpilogue disp out pc sp mem
  have plan := Registry.PC.Avoid.followOther (i := s) Leaf.input
    (SlotModel.kernelHandler (sig := sig) hb.2.1) ready kernel code (.refl _)
  rcases toPoint rfl (cov.mono (Nat.le_of_lt upper)) (Nat.le_of_lt upper) plan.history.toPrefix
    (Preserves.of_step fun _ tick => metadata
      (tick.1.1.frame.mono fun _ hp => .inr hp)) with done |
      ⟨r,sr,upper₂,post,lastSpan,len,ready₂,seg₂,keep₂,data₂,_,vw,⟨sch,vmem⟩,mt⟩
  · exact .inl ((pre.trans mid).trans done)
  have fr : Frame Inputs (traceWith e sig b s).cpu.external (traceWith e sig b r).cpu.external := by
    have mm := mt.mem
    rw [vmem] at mm
    exact mm
  have tail := lastSpan.map (Q := ExecLeafTick w e sig) fun _ _ _ _ _ hit => exitLeaf hit
  have edges : Span e sig (RunEdge w e sig) 0 b r (traceWith e sig b r) :=
    ((entry.here.inv.1.trans (h.history.map fun _ _ _ _ _ hit => (hit.tick b).step)).trans
      (reapSpan.map fun _ _ _ _ edge hit => (hit.1.checks (b := b) hb.1 edge).1.1.1.1.step)).trans
      (tail.map fun _ _ _ _ _ hit =>
        (NetRun.DenialVisit.Leaf.checked (b := b) hb.1 hit).1.1.1.1.step)
  have journal := tail.map (Q := Registry.PC.Journal.Step w e sig)
    fun _ _ _ _ _ hit => execLeafJournal hit
  have endAt := exitedStop h hb entry.src entry.log stop.ordinary relSpan keepR othersR sub path
    unmap out scan mem journal (by omega) fr (keepS.trans keep₂) (dataS.trans data₂) ready₂ seg₂
    ⟨vw,sch,mt⟩ edges (cov.mono (Nat.le_of_lt upper₂)) rfl (by omega)
  exact .inr ⟨r,_,by omega,(Nat.le_of_lt upper₂),rfl,(pre.trans mid).trans post,.exit endAt.1 endAt.2.1⟩

end Kernel.Proofs.Direct.ProcessOutside.Exec
