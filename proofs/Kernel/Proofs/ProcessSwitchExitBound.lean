import Kernel.Proofs.ProcessSwitchImageExit
import Kernel.Proofs.ProcessSwitchReapBound
import Kernel.Proofs.BlockedOriginOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.ProcessExit (exitedStop exitStackBase)
open SlotModel.ProcessExit.VisitExitGroup (exitTyped exitKeepW exitReap exitEpilogue)
open RunGuardCold.Fresh (FreshKeepW)
open PipeRetry (OtherCalls beforeBound ordinaryKeeps)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

theorem exitBound : OtherCalls (· = 25) := by
  intro w e sig b k i n ip last entry call nr lt _ limit
  have p := entry.here
  have hb := p.boot
  have src := entry.src
  obtain ⟨_,_,head⟩ := exitTyped call (BitVec.eq_of_toNat_eq nr)
  obtain ⟨l,y,kl,hi,_,_,first,h,disp⟩ :=
    beforeBound limit hb head (fun _ _ hit => ordinaryKeeps (b := b) hb.1 hit)
      rfl p.covered lt
  have stop : Assembly.Slice.ExitStop w e sig b k i l y :=
    ⟨⟨p,src,entry.log,n,ip,h⟩,disp⟩
  obtain ⟨_,reap⟩ := exitReap h hb src
  obtain ⟨s,u,lo1,upper,reapSpan,atS,second,jj,c,t,z,relSpan,keepR,othersR,sub,path,
    unmap,out,scan,ready,kernel,keepS,dataS,pc,sp,mem⟩ :=
    beforePrefix limit hb reap.toPrefix (fun _ edge hit => exitKeep hb.1 edge hit)
      h.state h.covered hi
  have covS := (reapSpan.traced h.state h.covered).1
  have code := exitEpilogue disp out pc sp mem
  have plan := Registry.PC.Avoid.followOther (i := s)
    (Widen.input fun _ hp => Registry.PC.Journal.kept_input hp)
    (SlotModel.kernelHandler (sig := sig) hb.2.1) ready kernel code (.refl _)
  obtain ⟨r,f,lo2,upper2,tail,atF,third,ready2,seg2,keep2,data2,_,vw,⟨sch,vmem⟩,mt⟩ :=
    beforeBound limit hb plan (fun _ _ hit => ordinaryKeeps (b := b) hb.1
      (.inr (RowLeaf.fixed (P := Registry.PC.Journal.kept) hit))) atS covS upper
  have fr : Frame Inputs u.cpu.external f.cpu.external := by
    have mm := mt.mem
    rw [vmem] at mm
    exact mm
  have cov := (tail.traced atS covS).1
  have edges : Span e sig (RunEdge w e sig) 0 b r f :=
    ((p.inv.1.trans (h.history.map fun _ _ _ _ _ hit => (hit.tick b).step)).trans
      (reapSpan.map fun _ _ _ _ edge hit => (hit.checks (b := b) hb.1 edge).1.1.1.1.step)).trans
      (tail.map fun _ _ _ _ _ hit =>
        (Leaf.checked (P := Registry.PC.Journal.kept) (b := b) hb.1 hit).1.1.1.1.step)
  have journal := tail.map (Q := Registry.PC.Journal.Step w e sig)
    fun _ _ _ _ _ hit => SlotModel.ProcessRun.Family.execLeafJournal hit
  have endAt := exitedStop h hb src entry.log stop.ordinary relSpan keepR othersR sub path unmap out
    scan mem journal (by omega) fr (keepS.trans keep2) (dataS.trans data2) ready2 seg2
    ⟨vw,sch,mt⟩ edges cov atF (by omega)
  refine ⟨r,f,by omega,upper2,approachExited endAt.1 endAt.2.1,?_,
    noTransferJoin first (noTransferJoin second third)⟩
  intro v wait
  have alive := (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) v).mpr (.inr wait.1)
  obtain ⟨ne,live⟩ := (SlotModel.FaultDispatch.exitLive out mem fr v).mp alive
  have held := FreshKeepW.held (exitKeepW h) ne
  have readsY := pidPeerReads entry ne h.history held
  have survivor := SlotModel.FaultDispatch.exitSurvivorFrame (u := u) (f := f)
    exitStackBase out mem fr ne live
  have scanK := scan.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ step => step.1.kernel
  have tailK := journal.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ step => step.1.kernel
  have tables := SlotModel.ProcessRun.Orphan.final_tables (mem.trans fr)
  have readsF := (orphanReads out exitStackBase path ne).trans
    (kernelReads hb.1 (scanK.trans tailK) tables v)
  exact ⟨ne,(held.mono fun _ hp => IssueBytes.held hp).trans
    (survivor.mono fun _ hp => hp.survivor),readsY.trans readsF⟩

end Kernel.Proofs.Direct.ProcessSwitch
