import Kernel.Proofs.ProcessOutsideCwdCopy
import Kernel.Proofs.ProcessOutsideCwdWalk

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Cwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (Widen)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k n : Nat} {x : View} {Q : View → Prop}

theorem follow (base : PlatformState) (slot : Fin 16) (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (cert : Save.Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Tick w e sig base slot) n k a (fun t c =>
      SegEnd w e sig base k a t c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (sig := sig) (Widen.input Keep.input)
    (SlotModel.kernelHandler he) rd kc (replyLeaf cert) mt
  refine (path.history.map (Q := Tick w e sig base slot)
    fun _ _ _ _ _ s => s.1.1.frame.mono fun _ hp => .inl (.inr hp)).weaken ?_
  rintro t c ⟨span,_,rd',kc',kp,dk,_,out⟩
  exact ⟨SegEnd.ofHistory (span.map fun _ _ _ _ _ s => leafHistory s) rd rd' kc' kp dk,out⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem filterCert (proof : Save.Safe.Proof n x Q) :
    Save.Safe.Proof n x (fun y => Q y ∧ Frame (Window 0x62a9c0 22) x.ram y.ram) := by
  induction proof with
  | done out => exact .done ⟨out,.refl _⟩
  | issue site pc guard safe _ ih =>
    refine .issue site pc guard safe fun q => (ih q).weaken fun _ out => ⟨out.1,?_⟩
    exact ((SlotModel.SysTransition.journalFrame _ (safe q).2).mono fun _ hp =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inr hp))))))).trans out.2

end Kernel.Proofs.Direct.ProcessOutside.Cwd

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.OutsideCwdGet [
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
    Kernel.Proofs.Direct.ProcessOutside.Cwd.Tick,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.follow,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.filterCert =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.filterCert,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copySegment =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.copySegment
] in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem getcwdRow (enter : Enter) (reply : WideReply) : Row (fun r => r = 17) := by
  intro w e sig b j i n ip t physical call num cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 17 at num
  rcases enter physical call num (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.OutsideCwdGet.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter
      physical.src call pre src hist rd kc kp hm fresh hd mt
  rcases toPoint rfl (cov.mono (Nat.le_of_lt hl)) (Nat.le_of_lt hl) plan.toPrefix
      (Preserves.of_step fun _ hit => metadata hit) with
    done | ⟨r,lo,hi,after,⟨out,value⟩,_⟩
  · exact .inl (before.trans done)
  have rp := finishAt physical.src call pre src hist rd kp dk fresh hd mt out
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x204e80 := mt.pc.trans hd.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  refine reply physical call ?_ value.nonblocking (by omega) (Nat.le_of_lt hi) (before.trans after)
  obtain ⟨k,a,pre',src',body,desc,keep,kp',dk',same,mx,words⟩ := rp.route
  have fr : Frame (FreshKeepW i) a.cpu.external (traceWith e sig b r).cpu.external :=
    keep.mono fun _ hp => hp.1
  exact ⟨⟨k,a,pre',src',body.map (fun _ _ _ _ _ hit => .inl hit),desc,fr,kp',dk',mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    channelsOf physical.src call pre' src' body fr same,fixedOf physical.src call pre' src' body same⟩

end Kernel.Proofs.Direct.ProcessOutside
