import Kernel.Proofs.FamilyFilesDentsVisit
import Kernel.Proofs.FamilyFilesDentsBatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open VisitStatPath (vFollowLeaf)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h : PlatformState} {slot : Fin 16} {l : Nat} {n : BitVec 16}

theorem DentsLoop.batchV {j k : Nat} {a : PlatformState}
    (loop : DentsLoop (view h).regs (view h).ram n j (view a))
    (fd : DentsInput w e slot h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external)
    (seg : SegEnd w e sig b l h k a) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k a
      (DentsPacked w e sig b n l h) := by
  obtain ⟨cost,_,scan⟩ := loop.findV (b := b) (k := k) handler seg.ready seg.kernel
  have search := scan.map (Q := DentsVisit w e sig b) fun _ _ _ _ _ hit =>
    dentsOrdinary seg.ready.world hit
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (cost+len) k a
      (DentsPacked w e sig b n l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨cost+len,path⟩
  apply RunGuardCold.Cost.bindVariable search
  rintro u c ⟨front,mem,count,choice⟩
  have base := loop.base.after (mem.mono fun _ hp => hp.1)
  have seen := seg.trans front
  rcases choice with stop | ⟨pc,room,i,hi,idx⟩
  · exact ⟨0,.here ⟨seen,base,stop,j,loop.bounded,count⟩⟩
  obtain ⟨work,emit⟩ := count.emitV pc room hi idx fd handler hm seen base
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (work+len) u c
      (DentsPacked w e sig b n l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨work+len,path⟩
  apply RunGuardCold.Cost.bindVariable emit
  rintro v d ⟨middle,next⟩
  exact DentsLoop.batchV (j := j+1) (k := v) (a := d) next fd handler hm (seen.trans middle)
termination_by 56 - j
decreasing_by omega

theorem DentsInput.directoryV (fd : DentsInput w e slot h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x2043b0) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (DentsVisit w e sig b) cost l h
      (DentsPacked w e sig b (fstatNumber h slot) l h) := by
  have start : Framed.Proof 51 (view h)
      (DentsLoop (view h).regs (view h).ram (fstatNumber h slot) 0) := by
    apply AvoidCert.atPc pc
    apply AvoidCert.bind (k := 11)
      (dentsLookup (view h).regs (view h).flags (view h).ram slot
        fd.entry.proc fd.entry.sp fd.entry.ret fd.entry.cap fd.small fd.valid fd.dir fd.space)
    exact fun _ found => found.start fd.valid
  have run := vFollowLeaf (B := DentsVisitStep w e sig) (base := b) (k := l) handler
    fd.ctx.ready.toReady kc (fun hit => .inl hit) start
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (51+len) l h
      (DentsPacked w e sig b (fstatNumber h slot) l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨51+len,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro k a ⟨_,seg,x,loop,mt⟩
  exact (loop.transfer mt).batchV fd handler hm seg

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
