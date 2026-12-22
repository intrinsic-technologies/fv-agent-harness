import Kernel.Proofs.ProcessFileBytesVectorEntry
import Kernel.Proofs.ProcessFileBytesScalarCases
import Kernel.Proofs.ProcessFileSparseBridge
import Kernel.Proofs.ProcessPipeVectorFileResult
import Kernel.Proofs.ProcessFilesWriteLeafSpliceProof

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessView.Files (Applied Inode Description File)
open ProcessFiles (file_frame slot_at kind_at object_at atResult)
open ProcessFiles.WriteLeaf (BlockAtCall Splice spliceBody)
open ProcessPipeVector (Reports Supplies Payload fileReplyAt filePlanWithResult)
open ProcessOutside (noFilePlan vectorNoFilePlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i : Fin 16} {j n l : Nat} {ip : Addr} {o : Description} {u : Inode}

theorem vectorPlan (blocks : BlockAtCall w e sig b)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : ProcessView.nr (traceWith e sig b) j = 3) :
    Resume.PrefixPlan e sig SlotModel.VectorIO.Writev.File.Prior
      (j+1) (traceWith e sig b (j+1)) (fun t c =>
        c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
        (traceWith e sig b t = c → Applied (traceWith e sig b) j t →
          Published (traceWith e sig b) j t)) := by
  apply ((issuedArrival (num := 3) ent call nr (by decide)).map
    (Q := SlotModel.VectorIO.Writev.File.Prior) (fun _ _ _ _ _ hit => ⟨trivial,hit.2⟩)).bind
  rintro k h ⟨arr,lo,actual,front⟩
  subst h
  have a := arr.scalar
  have rows := arr.records
  have present := file_frame a.tables held
  obtain ⟨d,eq,slot⟩ := slot_at present
  have fd : (view (traceWith e sig b k)).regs[6] = bump d.val := by
    apply BitVec.eq_of_toNat_eq
    rw [a.fd,bump,addr_nat (by omega),eq]
  have bl := (issueBlocks blocks ent call).frame (a.tables.mono fun _ hp => .inl hp)
  have before := (front.preserves (Nat.le_of_lt lo) ent.src.resources.tables.boot.fs).2
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,mt⟩ := arr
  obtain ⟨ready,seg,caller,env,tables,_,io,code⟩ :=
    RunGuardCold.Fresh.writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  have trace := pre.traced rfl call.covered
  have atK := (hist.traced trace.2.1 trace.1).1
  apply (Vector.entry (fd := d) call.env atK caller env (by decide)
    ⟨fd,slot,kind_at present⟩ present bl ready seg tables io code).weaken
  rintro t c ⟨priv,pc,kept⟩
  refine ⟨priv,pc,?_⟩
  intro atT app
  subst c
  apply Vector.Transfer.publish call.start.origin.entered nr held app before rows
  have idx : SlotModel.DwordCompare.Write.fileIndex (view (traceWith e sig b k)) o = u.val :=
    object_at present
  rw [idx]
  exact kept

theorem vectorFile (blocks : BlockAtCall w e sig b)
    (answer : ProcessFilePool.WideAnswer) (schedule : ResumeAnswer)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : ProcessView.nr (traceWith e sig b) j = 3)
    (cov : CoveredPrefix e sig b l) (adj : Adjacent (traceWith e sig b) j l) :
    Visit (traceWith e sig b) j l := by
  obtain ⟨t,le,app,priv,_,pub⟩ := atResult call.covered (vectorPlan blocks ent call held nr)
    (fun _ _ h => ⟨h.1,h.2.1⟩) adj.order (.inl adj.later)
  let Q : Reports := fun _ _ => Splice
  have supply : Supplies Q := by
    intro w i o x hw src
    exact spliceBody hw (i ≠ 0) src o
  obtain ⟨rp,nb,long⟩ := fileReplyAt (R := Payload Q)
    (filePlanWithResult (Q := Q) supply) ent call nr held app
  have lt : t < l := by
    apply Nat.lt_of_le_of_ne le
    rintro rfl
    exact absurd (priv.symm.trans adj.later) (by decide)
  exact (pub rfl app).visit lt (afterReply answer schedule ent call rp nb long cov adj le)

theorem vectorRow (blocks : ∀ w e sig b, BlockAtCall w e sig b)
    (history : UserScans) (schedule : ScanBound) : WriteRow 3 := by
  intro w e sig b j i n ip l ent call num cov adj
  by_cases selected : ∃ o u, File (traceWith e sig b j) i
      (traceWith e sig b j).cpu.GPR[7].toNat o u
  · obtain ⟨o,u,held⟩ := selected
    exact vectorFile (blocks w e sig b) ProcessFilePool.wideAnswer
      (resumeAnswer history schedule) ent call held num cov adj
  exact otherWrite ProcessFilePool.wideAnswer history schedule noFilePlan
    (vectorNoFilePlan noFilePlan) ent call (.inr num) selected cov adj

end Kernel.Proofs.Direct.ProcessFileBytes
