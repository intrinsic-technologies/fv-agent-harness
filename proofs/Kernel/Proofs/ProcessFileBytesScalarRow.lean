import Kernel.Proofs.ProcessFileBytesScalarEnd
import Kernel.Proofs.ProcessFileBytesIssued
import Kernel.Proofs.ProcessFileBytesAnswer
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.ProcessFilesWriteLeafWords
import Kernel.Proofs.RunGuardFreshWide

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PhysKeep)
open RunGuardCold.Fresh (Tick Replied RepliedW FreshKeepW channelsOf fixedOf)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied Description Inode File)
open ProcessFiles (Prior file_frame slot_at kind_at atResult)
open ProcessFiles.WriteLeaf (BlockAtCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {i : Fin 16} {j n t l : Nat} {ip : Addr}
    {o : Description} {u : Inode}

theorem writeWide (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip t c) :
    RepliedW w e sig b j i ip t c := by
  obtain ⟨k,a,pre,src,body,desc,keep,kp,dk,same,mx,words⟩ := rp.route
  have fr : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    keep.mono fun _ hp => hp.1
  exact ⟨⟨k,a,pre,src,body.map (fun _ _ _ _ _ hit => .inl hit),desc,fr,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    channelsOf ent.src call pre src body fr same,fixedOf ent.src call pre src body same⟩

theorem scalarPlan (blocks : BlockAtCall w e sig b)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : ProcessView.nr (traceWith e sig b) j = 1) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (fun t c => RepliedW w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        j+1+1 ≤ t ∧ (traceWith e sig b t = c → Applied (traceWith e sig b) j t →
          Published (traceWith e sig b) j t)) := by
  apply (issuedArrival (num := 1) ent call nr (by decide)).bind
  rintro k h ⟨arr,lo,actual,front⟩
  subst h
  let h := traceWith e sig b k
  have a := arr.scalar
  have records := arr.records
  have present := file_frame a.tables held
  obtain ⟨d,eq,slot⟩ := slot_at present
  have fd : (view (traceWith e sig b k)).regs[6] = bump d.val := by
    apply BitVec.eq_of_toNat_eq
    rw [a.fd,bump,addr_nat (by omega),eq]
  have bl := (issueBlocks blocks ent call).frame (a.tables.mono fun _ hp => .inl hp)
  have before := (front.preserves (Nat.le_of_lt lo) ent.src.resources.tables.boot.fs).2
  obtain ⟨r,beforeState,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arr
  have hw := rd.world
  obtain ⟨ready,seg,wsrc,code⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,v,pos,path⟩ := markedWrite (w := w) (sig := sig) (C := i ≠ 0) (k := k) hw id
    (SlotModel.Trap.handler call.env) wsrc bl.toBlocks.toOwned ready seg code fd slot (kind_at present)
  have body := CopyGuard.Caller.PlanCost.map (CopyGuard.Caller.PlanCost.history path)
    (Q := RunGuardCold.Fresh.VisitRead.BodyCode (i ≠ 0) PhysKeep
      (SlotModel.HighCopy.PoolLog w) w e sig) fun _ _ _ _ _ step => step.1
  apply (RunGuardCold.Fresh.VisitRead.fileBody b body hm (kp.root.trans src.selected.root)
    hw (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
    (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic hw hp)).weaken
  rintro t c ⟨ticks,secure,mx,marked,long,post,cc,last⟩
  obtain ⟨rd2,sg,k2,d2,c2,bk,z,⟨result,ax⟩,rel,fr⟩ := post
  have rp := RunGuardCold.Fresh.finishOf
    (Q := SlotModel.DwordCompare.Write.RawPost w (view h) i 0x123feb0 0x200cae)
    ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx ⟨rd2,sg,k2,d2,c2,bk,z,result.raw,rel,fr⟩
    (fun _ out => RunGuardCold.Fresh.writeDone rfl wsrc out) cc
  refine ⟨writeWide ent call rp,?_,by omega,?_⟩
  · rw [rel.regs]
    exact result.nonblock
  intro atT app
  subst c
  have cover := (pre.traced rfl call.covered)
  have atK := (hist.traced cover.2.1 cover.1).1
  exact scalarPublished call.start.origin.entered nr held app before (by omega) records
    wsrc bl.toBlocks atK marked result ax rel last

theorem scalarFile (blocks : BlockAtCall w e sig b)
    (answer : ProcessFilePool.WideAnswer) (schedule : ResumeAnswer)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (nr : ProcessView.nr (traceWith e sig b) j = 1)
    (cov : CoveredPrefix e sig b l) (adj : Adjacent (traceWith e sig b) j l) :
    Visit (traceWith e sig b) j l := by
  obtain ⟨t,le,app,rp,nb,long,pub⟩ := atResult call.covered
    (scalarPlan blocks ent call held nr)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) adj.order (.inl adj.later)
  have lt : t < l := by
    apply Nat.lt_of_le_of_ne le
    rintro rfl
    exact absurd (rp.ready.core.priv.symm.trans adj.later) (by decide)
  exact (pub rfl app).visit lt (afterReply answer schedule ent call rp nb long cov adj le)

end Kernel.Proofs.Direct.ProcessFileBytes
