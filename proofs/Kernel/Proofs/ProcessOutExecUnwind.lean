import Kernel.Proofs.ProcessOutExecExit
import Kernel.Proofs.FamilyExecCommitOrphan

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open SlotModel.ProcessRun.Family
open SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Reply AtSchedule stateCell)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFramed
  Kernel.Proofs.Direct.ProcessOutside.Exec.ExitJournal refuse

variable {x : View} {i : Fin 16} {n : Nat} {Q : View → Prop}

private theorem driverBytes (p : Addr) (hp : Leaf.kept p) : Save.Protected p :=
  Or.imp_left (execDriverBytes p) hp

theorem driverLeaf (h : Save.Safe.Proof n x Q) : ExitJournal.Cert n x Q := by
  induction h with
  | done p => exact .done p
  | issue site pc guard safe _ ih =>
    exact .issue ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩ pc guard
      (fun q => (safe q).mono driverBytes) ih

theorem unwind (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201ace) (sp : x.regs[4] = 0x123fea0) (zero : x.regs[15] = 0) :
    ExitJournal.Cert 9 x (fun z => Reply i z ∧ z.regs[0] = 0 ∧ z.ram = x.ram) := by
  let rs : Direct.ProcessRun.Regs :=
    Vector.set (Vector.set (Vector.set (Vector.set (Vector.set (Vector.set x.regs
      3 Direct.Schedule.stackTF (by decide)) 12 (memLoad x.ram 0x123fef0 64) (by decide))
      13 (memLoad x.ram 0x123fef8 64) (by decide)) 14 (memLoad x.ram 0x123ff00 64) (by decide))
      15 (Kernel.Proofs.Direct.SlotModel.Schedule.stride i) (by decide))
      5 (memLoad x.ram 0x123ff10 64) (by decide)
  have start : ExecPre.AtRefusal rs 0 x := by
    refine ⟨pc,sp,zero,?_,?_,?_,?_,?_,?_,h.ret⟩
    all_goals simp [rs]
    · exact h.bx
    · exact h.stride
  apply AvoidCert.weaken (driverLeaf (ExitJournal.refuse start))
  intro z out
  exact ⟨⟨out.pc,out.sp,by simpa [rs] using out.bx,by simpa [rs] using out.stride⟩,
    out.value,out.ram⟩

theorem failedZero (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0) :
    ExitJournal.Cert 2 x (fun z => z.pc = 0x201ace ∧ z.regs[4] = 0x123fea0 ∧
      z.regs[15] = 0 ∧ z.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201c48 rfl unchanged rfl) with [Direct.Form.xor32X]
  refine AvoidCert.jump (markOther _ _ SlotModel.ProcessRun.ip201c4b rfl unchanged rfl)
    0x201ace (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simpa using sp,by simp,rfl⟩

theorem failedReply (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0) :
    ExitJournal.Cert 11 x (fun z => Reply i z ∧ z.regs[0] = 0 ∧ z.ram = x.ram) := by
  refine AvoidCert.bind (k := 9) (failedZero pc sp) ?_
  rintro z ⟨zp,zs,zero,mem⟩
  have words : ExecReplyWords i z.ram := by rw [mem]; exact h
  rw [← mem]
  exact unwind words zp zs zero

theorem deadReply (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0)
    (dead : memLoad x.ram (stateCell i) 32 ≠ 1) :
    ExitJournal.Cert 20 x (fun z => AtSchedule z ∧ z.ram = x.ram) := by
  refine AvoidCert.bind (k := 9) (failedReply h pc sp) ?_
  rintro z ⟨rep,_,mem⟩
  rw [← mem]
  exact ExitJournal.Checked.SlotModel.ProcessExit.exit_dispatch_tail rep
    (by rw [mem]; exact dead) (by rw [mem]; exact h.outer)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {f z u : PlatformState} {t s l : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem restore (scan : ExecScanned w e sig i f t z s u)
    (h : ExecOrphan w e sig i l f t z) (words : ExecReplyWords i f.cpu.external) :
    ExitJournal.Cert 26 (view u) (fun y => AtSchedule y ∧ y.ram = u.cpu.external) := by
  have saved := Orphan.final_saved execExitStack scan.mem h.entry.saved
  have pop := ExitJournal.Checked.SlotModel.ProcessRun.exit_restore (x := view u)
    scan.pc scan.sp execExitStack.area (by decide) saved
  have fr := Orphan.final_outer execExitStack scan.mem h.entry.stack
  have keep : Frame ExecReplyBytes f.cpu.external u.cpu.external := by
    refine fr.mono ?_
    intro p hp
    unfold ExecReplyBytes Window at hp
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  refine AvoidCert.bind (k := 20) pop fun y ret => ?_
  have back : ExecReplyWords i y.ram := by rw [ret.ram]; exact words.keep keep
  have stop : memLoad y.ram (stateCell i) 32 ≠ 1 := by rw [ret.ram]; exact scan.dead h
  have mem : y.ram = u.cpu.external := ret.ram
  rw [← mem]
  exact deadReply back ret.pc ret.sp stop

end Kernel.Proofs.Direct.ProcessOutside.Exec
