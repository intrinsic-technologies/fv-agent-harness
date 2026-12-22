import Kernel.Proofs.SysCallFcntlQuietPlan
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ProcessExecCommitResult

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open SlotModel.ProcessRun.Family
open SlotModel.SysTransition.Driver.Framed
set_option autoImplicit false

theorem driverJournal {x : View} {n : Nat} {Q : View → Prop}
    (cert : FilePC.Proof n x Q) : Ordinary.JournalCert n x Q :=
  SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.1.original,site.1.1.mxcsr⟩,site.1.1.skip⟩,site.2⟩)
    (cert.mono execDriverBytes)

end Kernel.Proofs.Direct.ProcessFiles.Exec

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.ExecCommitReply [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Exec.driverJournal,
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.map => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execImageSuccess
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecReplyWords.reply
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.Checked.SlotModel.ProcessRun.exit_restore
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.finishLeafPlanS

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessRun.Family
open SlotModel.SysTransition (Reply AtSchedule)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f u z : PlatformState} {k j n l t s : Nat} {ip : Addr}
  {x y : View} {m : Ram}

def ZeroAt (i : Fin 16) (m : Ram) (x : View) : Prop :=
  Reply i x ∧ x.regs[0] = 0 ∧ x.ram = m

theorem zeroAt (h : ExecReplyWords i m) (pc : x.pc = 0x201c48)
    (sp : x.regs[4] = 0x123fea0) (eq : x.ram = m) :
    Ordinary.JournalCert 11 x (ZeroAt i m) := by
  subst m
  exact Kernel.Proofs.ExecCommitReply.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecReplyWords.reply
    h pc sp

theorem ZeroAt.actual (h : ZeroAt i m x) (mt : Matches x y) :
    Reply i y ∧ y.regs[0] = 0 ∧ Frame Inputs m y.ram := by
  obtain ⟨rep,value,rfl⟩ := h
  exact ⟨⟨mt.pc.trans rep.pc,by rw [mt.regs,rep.sp],by rw [mt.regs,rep.bx],
    by rw [mt.regs,rep.stride]⟩,by rw [mt.regs,value],mt.mem⟩

theorem actualSchedule (h : AtSchedule x) (mt : Matches x y) : AtSchedule y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],
    (mt.mem.load (by direct_bounds)).trans h.ret⟩

variable [Kernel.Proofs.NetworkConfig]

theorem imageZero (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (words : ExecReplyWords i a.cpu.external) :
    Ordinary.JournalCert 23 (view f) (ZeroAt i f.cpu.external) := by
  obtain ⟨reply,_,saved⟩ := v.toExecRestoring.words vec words
  have first := Kernel.Proofs.ExecCommitReply.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execImageSuccess
    v.pc v.sp saved
  exact AvoidCert.bind (k := 11) first fun _ ret => zeroAt reply ret.1 ret.2.1 ret.2.2

theorem exitZero (scan : ExecScanned w e sig i f t z s u)
    (h : ExecOrphan w e sig i l f t z) (words : ExecReplyWords i f.cpu.external) :
    Ordinary.JournalCert 17 (view u) (ZeroAt i u.cpu.external) := by
  have saved := SlotModel.ProcessRun.Orphan.final_saved execExitStack scan.mem h.entry.saved
  have pop := Kernel.Proofs.ExecCommitReply.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.Checked.SlotModel.ProcessRun.exit_restore
    (x := view u) scan.pc scan.sp execExitStack.area (by decide) saved
  have fr := SlotModel.ProcessRun.Orphan.final_outer execExitStack scan.mem h.entry.stack
  have keep : Frame ExecReplyBytes f.cpu.external u.cpu.external := by
    apply fr.mono
    intro p hp
    unfold ExecReplyBytes Window at hp
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  exact AvoidCert.bind (k := 11) pop fun _ ret =>
    zeroAt (words.keep keep) ret.pc ret.sp ret.ram

end Kernel.Proofs.Direct.ProcessFiles.Exec
