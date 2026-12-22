import Kernel.Proofs.ProcessFilePoolFresh
import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessOutsideCwdGet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Cwd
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
  fun _ x y _ => x.cpu.CPL = 0 ∧ Frame ProcessFiles.FileKeep x.cpu.external y.cpu.external

theorem copyFrame (hw : valid w) (hit : CopyTick w e sig i k a c o) :
    a.cpu.CPL = 0 ∧ Frame ProcessFiles.FileKeep a.cpu.external c.cpu.external := by
  have sec := (CodeCheck.control hit).1
  have d := CodeCheck.dropRx (CodeCheck.dropSlot hit)
  have miss : StoresAvoid ProcessFiles.FileKeep e sig k a :=
    fun p v mem hp => d.1.2.1.1 p v mem (.inr (.inl (tableBytes hp)))
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  refine ⟨sec.priv.1,fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec) ?_)⟩
  intro p hp
  have := FsRun.TableBytes.records (tableBytes hp)
  unfold FsRun.Records at this
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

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
    fun _ _ _ _ _ s => ⟨s.1.1.kernel.priv.1,Image.joinMetadata
      (s.1.1.frame.mono fun _ hp => .inl (.inl (.inr hp)))
      (s.1.1.frame.mono fun _ hp => .inl (.inr hp))⟩).weaken ?_
  rintro t c ⟨span,_,rd',kc',kp,dk,_,out⟩
  exact ⟨SegEnd.ofHistory (span.map fun _ _ _ _ _ s => leafHistory s) rd rd' kc' kp dk,out⟩

end Kernel.Proofs.Direct.ProcessFilePool.Cwd
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FilePoolGetcwd [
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
    Kernel.Proofs.Direct.ProcessFilePool.Cwd.Tick,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.follow =>
    Kernel.Proofs.Direct.ProcessFilePool.Cwd.follow,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.filterCert =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.filterCert,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copySegment =>
    Kernel.Proofs.Direct.ProcessFilePool.Cwd.copySegment
] in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem getcwdRow (schedule : AnswerSchedule) : Row (fun r => r = 17) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t physical call num cov part _ fd o inode held
  obtain ⟨l,jl,hl,before,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 17) physical call num (by decide) part
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.FilePoolGetcwd.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter
      physical.src call pre src hist rd kc kp hm fresh hd mt
  obtain ⟨r,c,lo,hi,path,atC,⟨out,value⟩,_⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1) rfl (cov.mono hl) hl part.user
  subst c
  have after : Keeps (traceWith e sig b) l r := by
    obtain ⟨_,_,ticks⟩ := path.traced rfl (cov.mono hl)
    exact keepsOfFrames fun q low high => (ticks q low high).2
  have rp := RunGuardCold.Fresh.finishAt physical.src call pre src hist rd kp dk fresh hd mt out
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x204e80 := mt.pc.trans hd.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have reply : Keeps (traceWith e sig b) r t :=
    nonblocking schedule physical call (ProcessOutside.widenWrite physical call rp)
      value.nonblocking (by omega) hi cov part
  exact before.trans (Keeps.trans after reply (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
