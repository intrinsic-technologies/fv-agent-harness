import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFilePoolDirectory
import Kernel.Proofs.ProcessFileSparseTables
import Kernel.Proofs.ProcessOutVectorMoves

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open ProcessFilePool.Accounting (stateLow cwdLow)
open SlotModel.DwordCompare.Write (RawPost Source)
open WriteLeaf (MappedAt rowTransport headerFrame writtenId lowMetadata)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

private theorem writeFields {x z : View} {w : InitialWorld} {i : Fin 16} {s ret : Addr}
    (src : Source w i s ret x) (post : RawPost w x i s ret z) (u : Inode) :
    inoId z.ram u.val = inoId x.ram u.val ∧ inoRefs z.ram u.val = inoRefs x.ram u.val ∧
      inoMode z.ram u.val = inoMode x.ram u.val := by
  rcases post with low | ⟨o,v,out⟩
  · have eq := MetaAgree.of_agreeOn (FsRun.metadata_agreement (lowMetadata src.area low))
      (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
    exact ⟨(eq.id u.isLt).symm,(eq.ino u.val u.isLt 32 32 (by decide)).symm,(eq.mode u.isLt).symm⟩
  have := inodeAddr_bounds u.isLt
  refine ⟨writtenId src out u,?_,?_⟩
  · apply (headerFrame src out u).load
    exact Inside.plus (k := 32) (by omega) (by omega)
      fun _ lo hi => ⟨by unfold Window; omega,fun _ => by unfold Window; omega⟩
  apply (headerFrame src out u).load
  exact Inside.plus (k := 16) (by omega) (by omega)
    fun _ lo hi => ⟨by unfold Window; omega,fun _ => by unfold Window; omega⟩

theorem writeBodyBoth {x z : View} {w : InitialWorld} {i : Fin 16} {s ret : Addr}
    (src : Source w i s ret x) (post : RawPost w x i s ret z) (old : both x.ram) :
    both z.ram := by
  have words := writeFields src post
  have same := (RawPost.tables src post).2
  have low : Frame (fun p => p.toNat < 0x211d60) x.ram z.ram :=
    (RawPost.kept src post).mono fun _ hp => .inl hp
  refine ⟨kept old.1 (fun j hj => (words ⟨j,hj⟩).1)
    (fun j hj => (words ⟨j,hj⟩).2.1) ?_ ?_,?_⟩
  · intro u
    funext k
    obtain ⟨refs,tag,obj⟩ := rowTransport same k
    unfold desc
    rw [refs,tag,obj]
  · refine sameDirs ?_ (cwdLow low)
    intro v
    unfold active SlotModel.Schedule.stateWord
    rw [stateLow low v]
  intro u high free
  rw [(words u).2.2]
  exact old.2 u high ((words u).1.symm.trans free)

variable [Kernel.Proofs.NetworkConfig]

theorem writeBothAt : AtResult both MappedAt := by
  intro w e sig b j i n ip t c ent call ans old
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,z,result,mt,_⟩ := ans
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,rel⟩ := arr
  have start : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd rel)
  obtain ⟨_,_,input,_⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd rel
  exact readBoth (mt.direct.mem.mono fun _ hp => FsRun.Records.input hp)
    (writeBodyBoth input result.counted.raw (replyBoth start old))

theorem writePlanBoth : ProcessOutside.ScalarMoves (fun m r => both m → both r) := by
  intro w e sig a i s ret k C he hw Ci src ready seg kc
  obtain ⟨n,pos,plan⟩ := WriteLeaf.tablePlan (sig := sig) (k := k) (C := C)
    he hw Ci src ready seg kc
  refine ⟨n,pos,plan.weaken ?_⟩
  rintro l c ⟨res,_⟩
  refine ⟨res,?_⟩
  obtain ⟨_,_,_,_,_,_,z,out,mt,_⟩ := res.1
  intro old
  exact readBoth (mt.direct.mem.mono fun _ hp => FsRun.Records.input hp)
    (writeBodyBoth src out old)

theorem writevPlanBoth : ProcessOutside.VectorMoves both :=
  ProcessOutside.liftRecords (P := both) writePlanBoth readBoth

theorem retryWriteBoth : RetryRow both 1 :=
  WriteLeaf.scalarRetryOf (P := both) writePlanBoth

theorem retryWritevBoth : RetryRow both 3 :=
  WriteLeaf.vectorRetry writevPlanBoth

theorem writeBoth (scalar : ScalarRow both) (blocked : BlockedRow both) :
    CallRow both (fun nr => nr = 1) :=
  WriteLeaf.callRow scalar blocked writeBothAt

theorem writevBoth (scalar : ScalarRow both) (blocked : BlockedRow both) :
    CallRow both (fun nr => nr = 3) :=
  WriteLeaf.vectorCallRow replyBoth writevPlanBoth scalar blocked

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
