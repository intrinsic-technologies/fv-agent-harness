import Kernel.Proofs.ProcessFileBytesIssued
import Kernel.Proofs.ProcessFileBytesClock
import Kernel.Proofs.ProcessOutsideCwdGet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Cwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (CodeCheck StoresAvoid trap_bar)
open SlotModel.VisitGetcwd (CopyPost)
open SlotModel.FsRun.FamilyFiles (CopyContext)
open SlotModel.ProcessRun (GetcwdCopyAt)
open RunGuardCold.Fresh (SegEnd)
open NetRun.DenialVisit (Widen)
open ProcessOutside (Keep leafHistory replyLeaf)
open ProcessOutside.Cwd (CopyTick original)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n : Nat} {i : Fin 16} {np : Addr} {rs : Direct.ProcessRun.Regs}
  {o : StepObs} {x : View} {Q : View → Prop}

-- Match the arguments of the replayed directory lookup.
def Tick [Kernel.Proofs.NetworkConfig] (_w : InitialWorld) (_e : PlatformEnv) (_sig : SignalSchedule)
    (_base : PlatformState) (_i : Fin 16) : Check :=
  ProcessOutside.InodeTick

theorem copyFrame (hw : valid w) (hit : CopyTick w e sig i k a c o) :
    ProcessOutside.InodeTick k a c o := by
  have sec := (CodeCheck.control hit).1
  refine ⟨sec.priv.1,ProcessOutside.Cwd.copyFrame hw hit,?_⟩
  have miss : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outer := ProcessFiles.poolOutside hw hp
    exact SlotModel.HighCert.ExecValidation.slotOffPool i p v
      (sec.journal mem outer.2 outer.1.1) hp
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  exact fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec)
    (Direct.HighCopy.PoolBacked.off_nic hw))

theorem copySegment (base : PlatformState) (he : EnvValid c6iMetalLayout e)
    (ctx : CopyContext w e i a) (kc : SlotModel.KernelState a) (slot : i ≠ 0)
    (hm : restricted w a.cpu.external) (_back : UserRun.TrapBacked a.cpu.external)
    (copy : GetcwdCopyAt rs np (view a)) (proc : rs[7] = ProcessRun.entryAddr i) :
    ∃ m, Resume.PlanCost e sig (Tick w e sig base i) m k a (fun t c =>
      SegEnd w e sig base k a t c ∧ ∃ z, CopyPost i rs np (view a) z ∧
        Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  obtain ⟨n,plan⟩ := Kernel.Proofs.OutsideCwdCopy.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copyPlan
    (k := k) (sig := sig) he ctx kc slot copy proc
  have hw := ctx.ready.world
  have paired := SlotModel.SysTransition.PipeEffects.pairedPlan
    (J := SlotModel.UserCopy.Bulk.slotStores true i) base plan
    (fun s => CodeCheck.dropRx (CodeCheck.dropSlot (original s))) hm hw
    SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic hw)
  refine ⟨_,(paired.history.map (Q := Tick w e sig base i)
    fun _ _ _ _ _ hit => copyFrame hw hit.1).weaken ?_⟩
  rintro t c ⟨body,_,⟨⟨raw,_,res,code⟩,_⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2))
    (raw.map fun _ _ _ _ _ hit => (CodeCheck.control hit).1)
    (RunGuardCold.mxcsrSpan raw fun hit => (CodeCheck.check hit).1.1.1.2) res code

theorem follow (base : PlatformState) (slot : Fin 16) (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (cert : ProcessOutside.Save.Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Tick w e sig base slot) n k a (fun t c =>
      SegEnd w e sig base k a t c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (sig := sig) (Widen.input Keep.input)
    (SlotModel.kernelHandler he) rd kc (replyLeaf cert) mt
  refine (path.history.map (Q := Tick w e sig base slot)
    fun _ _ _ _ _ s => ⟨s.1.1.kernel.priv.1,
      s.1.1.frame.mono (fun _ hp => .inl (.inr hp)),
      (SlotModel.ClockRow.checkedOutside s.1.1.kernel).mono fun _ hp =>
        ProcessFiles.poolOutside rd.world hp⟩).weaken ?_
  rintro t c ⟨span,_,rd',kc',kp,dk,_,out⟩
  exact ⟨SegEnd.ofHistory (span.map fun _ _ _ _ _ s => leafHistory s) rd rd' kc' kp dk,out⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Cwd
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FileBytesGetcwd [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Safe.Proof,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdDenied =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdDenied,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdNoEnt =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdNoEnt,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdFrame =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdFrame,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdRootCall =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdRootCall,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdRootEinval =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdRootEinval,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdUnwind =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdUnwind,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.getcwdCopiedReturn =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.getcwdCopiedReturn,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.tailCall =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.tailCall,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.tailEinval =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.tailEinval,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.subdirSetup =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.subdirSetup,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed.loopRunK =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk.loopRunK,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.BodyTick =>
    Kernel.Proofs.Direct.ProcessFileBytes.Cwd.Tick,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.follow =>
    Kernel.Proofs.Direct.ProcessFileBytes.Cwd.follow,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.filterCert =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.filterCert,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copySegment =>
    Kernel.Proofs.Direct.ProcessFileBytes.Cwd.copySegment
] in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem getcwdRow (resume : ResumeAnswer) : NonWriteRow (fun r => r = 17) := by
  intro w e sig b j i n ip t physical call num cov adj
  obtain ⟨l,h,_,hl,arrived,jl,actual,before⟩ := KeyHandoff.before_user
    (issuedArrival (num := 17) physical call num (by decide)) rfl call.covered
    (fun hit => hit.2.1) adj.order adj.later
  subst h
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.FileBytesGetcwd.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter
      physical.src call pre src hist rd kc kp hm fresh hd mt
  obtain ⟨r,c,lo,hi,after,path,⟨out,value⟩,_⟩ :=
    Preserves.callback plan rfl (cov.mono hl) hl adj.later fun hit => hit
  have atC := (path.traced rfl (cov.mono hl)).2.1
  subst c
  have rp := RunGuardCold.Fresh.finishAt physical.src call pre src hist rd kp dk fresh hd mt out
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x204e80 := mt.pc.trans hd.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have tail := afterReply ProcessFilePool.wideAnswer resume physical call
    (ProcessOutside.widenWrite physical call rp) value.nonblocking (by omega) cov adj hi
  have first : Throughout (traceWith e sig b) (j+1) l :=
    fun p jp pl => before p (Nat.le_of_lt jp) pl
  exact ((first.preserves jl).trans after (by omega) (entryInvariant physical)).2.trans tail hi

end Kernel.Proofs.Direct.ProcessFileBytes
