import Kernel.Proofs.ProcessFilePoolExecBody
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.FamilyExecSlotOrphan

namespace Kernel.Proofs.Direct.ProcessFilePool.Image
open NetRun.DenialVisit (LeafCert)
set_option autoImplicit false

theorem driverLeaf {x : View} {n : Nat} {Q : View → Prop}
    (h : LoaderBoundary.AvoidCert Protected NetRun.Pid.Checked n x Q) :
    LeafCert ReplyBytes n x Q :=
  replyCertificate h

end Kernel.Proofs.Direct.ProcessFilePool.Image

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.PoolDead [
  Kernel.Proofs.Registry.PC.Journal.kept => Kernel.Proofs.Direct.ProcessFilePool.ReplyBytes,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessFilePool.Protected,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeaf =>
    Kernel.Proofs.Direct.ProcessFilePool.Image.driverLeaf
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecScanned.restore

namespace Kernel.Proofs.Direct.ProcessFilePool.Image
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Registry.PC
open ProcessFiles (FileKeep)
open ProcessFiles.Exec (WithBytes)
open NetRun.DenialVisit (Leaf Widen PhysicalEntry LiveQueueVisits)
open ProcessOutside.ScheduleProof (SchedulerOf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c f z : PlatformState} {k j l t : Nat} {ip : Addr} {o : StepObs} {irq : Prop}

private theorem fieldFrame (m : Ram) (i : Fin 16) {off n : Nat} (v : BitVec n)
    (hi : off + n/8 ≤ 912) :
    Frame (Window 0x222ae0 0x206800) m (memStore m (fieldAddr i off) v) := by
  have := field_nat i (off := off) (by omega)
  have := i.isLt
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo high
  unfold Window at hp
  omega

theorem orphanFrame (h : SlotModel.FaultDispatch.OrphanScan.Physical.Action e sig k a c irq)
    (files : Frame Registry.fileBytes a.cpu.external c.cpu.external) :
    Frame FileKeep a.cpu.external c.cpu.external := by
  apply joinFrames files
  have input : ∀ p, Window 0x222ae0 0x206800 p → Inputs p := by
    intro p hp
    unfold Window at hp
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  rcases h with ⟨_,fr⟩ | ⟨d,ok,_,fr⟩
  · exact fr.mono input
  refine Frame.trans ?_ (fr.mono input)
  cases ok with
  | quiet => exact .refl _
  | detach v => exact fieldFrame _ v (off := 696) 0#32 (by decide)
  | release v => exact fieldFrame _ v (off := 688) 0#64 (by decide)
  | status v code => exact fieldFrame _ v (off := 720) code (by decide)
  | zombie v => exact fieldFrame _ v (off := 688) 3#32 (by decide)

variable [Kernel.Proofs.NetworkConfig]

private theorem leaf (h : Leaf ReplyBytes w e sig k a c o) :
    WithBytes FileKeep (ExecLeafTick w e sig) k a c o := by
  obtain ⟨⟨s,skip⟩,rx⟩ := h
  refine ⟨⟨⟨s.mono ?_,skip⟩,rx⟩,
    joinMetadata (s.frame.mono fun _ hp => .inl (.inl (.inl (.inr hp))))
      (s.frame.mono fun _ hp => .inl (.inr hp))⟩
  rintro p ((role | file) | extra)
  · exact .inl (.inl (.inl (RunGuardCold.Fresh.kept_roles p role)))
  · exact .inl (.inl (.inl (.inr file)))
  exact .inr extra

theorem returnPlan (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (WithBytes FileKeep (ExecReturnTick w e sig))
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 26) t z
      (ExecReturned w e sig i f t z) := by
  refine ((h.scanPlanS v hb cut).map (Q := WithBytes FileKeep (ExecReturnTick w e sig))
    fun _ _ _ _ _ hit => ⟨.inl hit.physical.logged,
      orphanFrame hit.physical.action hit.physical.logged.1.files⟩).bind (m := 26) ?_
  intro s u scan
  have code := Kernel.Proofs.PoolDead.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecScanned.restore
    scan h (words.keep v.reply)
  have plan := Avoid.followOther (i := s) (Widen.input ReplyBytes.input)
    (SlotModel.kernelHandler (sig := sig) hb.2.1) scan.ready scan.kernel code (.refl _)
  apply (plan.history.map (Q := WithBytes FileKeep (ExecReturnTick w e sig))
    fun _ _ _ _ _ hit => ⟨.inr (leaf hit).1,(leaf hit).2⟩).weaken
  rintro n d ⟨tail,len,ready,seg,keep,data,_,y,⟨sch,mem⟩,mt⟩
  have fr := mt.mem
  rw [mem] at fr
  have log := tail.map (Q := ExecLeafTick w e sig) fun _ _ _ _ _ hit => (leaf hit).1
  refine ⟨⟨s,u,scan,log,len,fr⟩,scan.kept.trans keep,scan.data.trans data,ready,seg,?_⟩
  exact ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩

theorem afterOrphan {m : Nat} (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (pre : Span e sig (ExecCleanupTick w e sig b f i) l f t z)
    (actual : traceWith e sig b t = z) (cov : CoveredPrefix e sig b m)
    (part : Interval (traceWith e sig b) k m) (kt : k < t) (le : t ≤ m) :
    Keeps (traceWith e sig b) t m := by
  have plan := returnPlan h v ent.here.boot cut words
  obtain ⟨r,d,path,hi,out⟩ :=
    KeyHandoff.before_user plan.toPrefix actual (cov.mono le)
      (fun hit => hit.1.elim (fun s => s.1.kernel.priv.1)
        (fun s => s.1.1.kernel.priv.1)) le part.user
  have tr := path.fold (fun q _ => t ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atD,ticks⟩ := path.traced actual (cov.mono le)
  have span : Span e sig (ExecExitTick w e sig b f i) l f r d :=
    (pre.map (Q := ExecExitTick w e sig b f i) fun _ _ _ _ _ s => .inl s).trans
      (path.map fun _ _ _ _ _ s => .inr s.1)
  have stop := out.exitedFrom v h cut span
  have head : Keeps (traceWith e sig b) t r :=
    keepsOfFrames fun q low high => (ticks q low high).2
  intro fd o u held
  exact head.trans (fromScheduled occ schedule ent (.exit stop.1 stop.2.1) atD cov (by omega) hi
    (fun q low high => part.quiet q (by omega) high) part.user
    (fun q low high => part.live q (by omega) high)) tr held

end Kernel.Proofs.Direct.ProcessFilePool.Image
