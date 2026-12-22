import Kernel.Proofs.ProcessFileBytesRouted
import Kernel.Proofs.ProcessOutsideFcntl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (PidStep)
open ProcessOutside (InodeTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true

theorem flagsEntry {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a c : PlatformState} {o : StepObs}
    (hw : valid w) (h : ProcessOutside.Flags.Entry w e sig k a c o) :
    InodeTick k a c o := by
  have step : PidStep w e sig k a c o :=
    h.1.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)
  exact ProcessOutside.inodeTick (ProcessOutside.fileTickOfPid hw step h.2)

theorem fcntlRow (resume : ResumeAnswer) : NonWriteRow (fun r => r = 29) := by
  intro w e sig b j i n ip t ent call nr cov adj
  have hw := ent.here.boot.1
  have raw : regRax (traceWith e sig b j).cpu = 29 := BitVec.eq_of_toNat_eq nr
  obtain ⟨l,jl,hl,before,_,k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩ :=
    routed (num := 29) hw call nr (by decide) adj
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.OutsideFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody.bodyPlanKeep
      call ent.src pre src hist sel kp dk fresh hd mt raw
  obtain ⟨m,c,lo,hi,mid,path,⟨r,post,res,_,peers⟩,_⟩ :=
    Preserves.callback plan rfl (cov.mono hl) hl adj.later (by
      intro q u v o hit
      rcases hit with first | ⟨_,leaf⟩
      · exact flagsEntry hw first
      have step := leaf.1.1.1.kernel
      exact ⟨step.priv.1,leaf.1.1.1.frame.mono (fun _ hp => .inr (.inr hp)),
        (SlotModel.ClockRow.checkedOutside step).mono fun _ hp => ProcessFiles.poolOutside hw hp⟩)
  have actual := (path.traced rfl (cov.mono hl)).2.1
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m c :=
    ⟨ent.here,ent.src,chk,call,post⟩
  have stop : Stopped w e sig b j i m c :=
    ⟨⟨r,pick.ready (by decide) res⟩,fun v ne => (peers v ne).mono fun _ hp => hp.held⟩
  exact ((before.trans mid (by omega)) (entryInvariant ent)).2.trans
    (resume ent stop actual cov (by omega) hi adj) hi

end Kernel.Proofs.Direct.ProcessFileBytes
