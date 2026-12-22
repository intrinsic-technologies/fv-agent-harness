import Kernel.Proofs.ProcessPipeVectorFilePlan
import Kernel.Proofs.ProcessFileSparseSegment
import Kernel.Proofs.NicAdminMacWriteClosed
import Kernel.Proofs.RunGuardFreshWide

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessFiles (Prior arrival file_frame slot_at kind_at atResult)
open ProcessView.Files (File Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {R : FileReport} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l : Nat} {i : Fin 16} {ip : Addr} {o : Fin 128} {u : Fin 256}

private theorem fileResultBetween (plan : FilePlan R)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 3)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      ∃ k a, k ≤ t ∧ ProcessFiles.Arrived w e sig b j i ip 3 k a ∧
        R w e sig i o k a t (traceWith e sig b t) := by
  have path : Resume.PrefixPlan e sig (Prior (fun _ _ _ _ => True))
      (j+1) (traceWith e sig b (j+1)) (fun t c =>
        c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        ∃ k a, k ≤ t ∧ ProcessFiles.Arrived w e sig b j i ip 3 k a ∧ R w e sig i o k a t c) := by
    apply ((arrival ent call nr (by decide)).map (Q := Prior (fun _ _ _ _ => True))
      (fun _ _ _ _ _ hit => ⟨trivial,hit.2⟩)).bind
    intro k a arrived
    have input := arrived.scalar
    have present := file_frame input.tables held
    obtain ⟨d,eq,slot⟩ := slot_at present
    have fd : (view a).regs[6] = bump d.val := by
      apply BitVec.eq_of_toNat_eq
      rw [input.fd,bump,addr_nat (by omega),eq]
    have entry := arrived
    obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,mt⟩ := arrived
    obtain ⟨ready,seg,caller,env,tables,_,io,code⟩ :=
      RunGuardCold.Fresh.writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
    obtain ⟨m,run⟩ := plan (sig := sig) (k := k) (d := d) (o := o)
      call.env caller env fd slot (kind_at present) ready seg tables io code
    apply run.history.toPrefix.weaken
    rintro t c ⟨_,elapsed,priv,pc,nb,out⟩
    exact ⟨priv,pc,nb,k,a,Nat.le_trans (Nat.le_add_right k m) elapsed,entry,out⟩
  obtain ⟨t,le,app,_,_,nb,out⟩ :=
    atResult call.covered path (fun _ _ done => ⟨done.1,done.2.1⟩) lt seen
  exact ⟨t,le,app,nb,out⟩

theorem fileResultAt (plan : FilePlan R) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 3)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      ∃ k a, ProcessFiles.Arrived w e sig b j i ip 3 k a ∧ R w e sig i o k a t (traceWith e sig b t) := by
  obtain ⟨t,le,app,nb,k,a,_,arr,out⟩ := fileResultBetween plan ent call nr held lt seen
  exact ⟨t,le,app,nb,k,a,arr,out⟩

theorem fileBridge : FileBridge := by
  intro R plan w e sig b j i n ip t o u ent call
  refine fun nr held applied => ?_
  obtain ⟨d,_,first,out⟩ :=
    fileResultAt plan ent call nr held applied.order (.inr applied.pc)
  have same := ProcessFiles.unique first applied
  subst d
  exact out

open SlotModel.SysTransition
open RunGuardCold.Fresh (Tick RepliedW FreshKeepW channelsOf fixedOf)

omit [Kernel.Proofs.NetworkConfig] in
private theorem regularCalls : WriteFileCalls := by
  intro w C i s ret x hw _ src o reg
  have safe := SlotModel.DwordCompare.Write.physAway w
  have kept : SlotModel.RamfsWrite.Away w ParkKeep :=
    ⟨fun p hp => safe.stack p (.inl hp),
      fun p lo hi hp => safe.meta p lo hi (.inl hp),
      fun p log hp => safe.pool p log (.inl hp)⟩
  obtain ⟨cost,v,_,run⟩ := SlotModel.RamfsWrite.fileTracks hw kept C src o reg
  exact ⟨cost,v,run⟩

private theorem freshTicks {k t : Nat} {a c : PlatformState}
    (hw : valid w) (hm : restricted w a.cpu.external)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (path : Span e sig (ProcessOutside.OutSeg w e sig (i ≠ 0)
      (SlotModel.HighCopy.PoolLog w)) k a t c) :
    Span e sig (Tick w e sig b) k a t c := by
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
      Span e sig (Tick w e sig b) k a t c from this.2.2
  refine path.fold (fun r y => restricted w y.cpu.external ∧
    y.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ Span e sig (Tick w e sig b) k a r y)
    ⟨hm,root,.zero _ _⟩ ?_
  rintro r x y obs ⟨mem,cr,prev⟩ edge hit
  have secure := (CodeCheck.control hit).1
  have read : ReadsAt e sig r x := by
    by_cases zero : i = 0
    · apply reads_service
      intro slot active
      rw [(SlotModel.Kept.raise x (sig r)).root,cr,Direct.Schedule.active_slot] at active
      exact (Option.some.inj active).symm.trans zero
    exact (CodeCheck.check hit).2 zero
  have rich : ParkRich w e sig b r x y obs :=
    ⟨⟨⟨secure.priv.1,(CodeCheck.control hit).2,secure.run,secure.modelReplay mem,
        .inl secure.live.uart⟩,trap_guard_at secure read⟩,
      NonRow.parkStep secure hw (CodeCheck.check hit).1.1 (CodeCheck.skip hit)
        (CodeCheck.check hit).1.2 (fun _ _ hp => PoolLog.not_dma hp)
        (fun _ _ hp => PoolLog.not_nic hw hp)⟩
  exact ⟨secure.retain mem,secure.kept.root.trans cr,
    prev.snoc edge (.inr (.inr ⟨ParkRich.tick rich,CodeCheck.paired hit⟩))⟩

theorem fileReplyAt (plan : FilePlan (fun w e sig i o k a t c =>
    (SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (SlotModel.VectorIO.Writev.WritevDone w 0x123fda0 0x200cae (view a)) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS) ∧ R w e sig i o k a t c))
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 3)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (app : Applied (traceWith e sig b) j l) :
    RepliedW w e sig b j i ip l (traceWith e sig b l) ∧
      (view (traceWith e sig b l)).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ l := by
  obtain ⟨t,_,first,nb,k,a,bound,arr,out⟩ :=
    fileResultBetween plan ent call nr held app.order (.inr app.pc)
  have same := ProcessFiles.unique first app
  subst t
  obtain ⟨⟨post,code⟩,_⟩ := out
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arr
  obtain ⟨ready,seg,caller,env,fs,_,io,cs⟩ :=
    RunGuardCold.Fresh.writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨covered,actual,_⟩ := hist.traced src.state src.covered
  have lo := pre.fold (fun r _ => j < r) (Nat.lt_succ_self j)
    (fun _ _ _ _ old _ _ => Nat.lt_succ_of_lt old)
  have before := hist.fold (fun r _ => j < r) lo
    (fun _ _ _ _ old _ _ => Nat.lt_succ_of_lt old)
  have strict : k < l := by
    rcases Nat.lt_or_eq_of_le bound with lt | eq
    · exact lt
    subst k
    have start : (traceWith e sig b l).cpu.RIP = 0x2029c0 := by
      rw [actual]
      exact caller.pc
    exact absurd (start.symm.trans app.pc) (by decide)
  obtain ⟨_,_,journal⟩ := SlotModel.VectorIO.Writev.writevTrapPlanW
    (C := i ≠ 0) (sig := sig) (j := k) call.env caller env (by decide) id
    regularCalls ready seg fs io cs
  have run := journal.map
    (Q := ProcessOutside.OutSeg w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w))
    fun _ _ _ _ _ hit => ⟨⟨CodeCheck.control hit,(CodeCheck.check hit).1⟩,CodeCheck.skip hit⟩
  obtain ⟨c,path⟩ := run.toPrefix.throughUntil bound (by
    rintro r y span lt ⟨res,_⟩
    have later := span.fold (fun p _ => j < p) before
      (fun _ _ _ _ old _ _ => Nat.lt_succ_of_lt old)
    apply app.first r later lt
    rw [(span.traced actual covered).2.1]
    obtain ⟨z,done,rel,_⟩ := res.2.2.2.2.2.2
    exact rel.pc.trans done.pc)
  have endpoint := (path.traced actual covered).2.1
  subst c
  have ticks := freshTicks (b := b) rd.world hm (kp.root.trans src.selected.root) path
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (RunGuardCold.Fresh.writevEndAt (J := SlotModel.HighCopy.PoolLog w) kc ticks
      (path.map fun _ _ _ _ _ s => (CodeCheck.control s).1)
      (RunGuardCold.mxcsrSpan path (fun s => (CodeCheck.check s).1.2)) post code)
  obtain ⟨p,d,front,dispatch,body,desc,keep,kd,data,ch,mx,words⟩ := rp.route
  have fr : Frame (FreshKeepW i) d.cpu.external (traceWith e sig b l).cpu.external :=
    keep.mono fun _ hp => hp.1
  exact ⟨⟨⟨p,d,front,dispatch,body.map (fun _ _ _ _ _ hit => .inl hit),
      desc,fr,kd,data,mx,words⟩,rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,
      rp.prior,rp.tables,rp.io,rp.dma,channelsOf ent.src call front dispatch body fr ch,
      fixedOf ent.src call front dispatch body ch⟩,nb,Nat.le_trans (Nat.succ_le_succ before) strict⟩

end Kernel.Proofs.Direct.ProcessPipeVector
