import Kernel.Proofs.FamilyExecCommitRelease
import Kernel.Proofs.FamilyExecPreRefuse
import Kernel.Proofs.ProcessRunExitCosted
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev kept := Widen Journal.kept
abbrev Cert := Avoid.OtherCert kept

leaf_journal_in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal SlotModel.ProcessRun.exit_restore
leaf_journal_in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal SlotModel.ProcessExit.exit_dispatch_tail

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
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

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecChecked refuse
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFramed refuse

variable {x y : View} {i : Fin 16} {m r : Ram} {n : Nat} {Q : View → Prop}

theorem execDriverBytes (p : Addr) (hp : Widen Journal.kept p) : Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected p := by
  rcases hp with (role | files) | fresh
  · exact .inl (.inl (.inl (.inl (.inr role))))
  · exact .inl (.inl (.inr files))
  · rcases Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.fromGuard fresh with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words

theorem execDriverLeaf (h : Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof n x Q) : PhysicalJournal.Cert n x Q := by
  induction h with
  | done p => exact .done p
  | issue site pc guard safe _ ih =>
    exact .issue ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩ pc guard
      (fun q => (safe q).mono execDriverBytes) ih

structure ExecReplyWords (i : Fin 16) (m : Ram) : Prop where
  bx : memLoad m 0x123fee8 64 = Direct.Schedule.stackTF
  stride : memLoad m 0x123ff08 64 = Kernel.Proofs.Direct.SlotModel.Schedule.stride i
  ret : memLoad m 0x123ff18 64 = 0x200cae
  outer : memLoad m 0x123ff48 64 = 0x2070b2

theorem ExecReplyWords.keep (h : ExecReplyWords i m) (fr : Frame ExecReplyBytes m r) :
    ExecReplyWords i r := by
  refine ⟨(fr.load ?_).trans h.bx,(fr.load ?_).trans h.stride,
    (fr.load ?_).trans h.ret,(fr.load ?_).trans h.outer⟩
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    unfold ExecReplyBytes Window
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem ExecReplyWords.unwind (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201ace) (sp : x.regs[4] = 0x123fea0) (zero : x.regs[15] = 0) :
    PhysicalJournal.Cert 9 x (fun z => Reply i z ∧ z.regs[0] = 0 ∧ z.ram = x.ram) := by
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
  apply PhysicalJournal.Cert.weaken (execDriverLeaf (ExecFramed.refuse start))
  intro z out
  exact ⟨⟨out.pc,out.sp,by simpa [rs] using out.bx,by simpa [rs] using out.stride⟩,
    out.value,out.ram⟩

theorem execZero (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0) :
    PhysicalJournal.Cert 2 x (fun z => z.pc = 0x201ace ∧ z.regs[4] = 0x123fea0 ∧
      z.regs[15] = 0 ∧ z.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201c48 rfl unchanged rfl) with [Direct.Form.xor32X]
  refine AvoidCert.jump (markOther _ _ SlotModel.ProcessRun.ip201c4b rfl unchanged rfl)
    0x201ace (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simpa using sp,by simp,rfl⟩

theorem ExecReplyWords.reply (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0) :
    PhysicalJournal.Cert 11 x (fun z => Reply i z ∧ z.regs[0] = 0 ∧ z.ram = x.ram) := by
  refine PhysicalJournal.Cert.bind (m := 9) (execZero pc sp) ?_
  rintro z ⟨zp,zs,zero,mem⟩
  have words : ExecReplyWords i z.ram := by rw [mem]; exact h
  rw [← mem]
  exact words.unwind zp zs zero

theorem ExecReplyWords.dead (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0)
    (dead : memLoad x.ram (stateCell i) 32 ≠ 1) :
    PhysicalJournal.Cert 20 x (fun z => AtSchedule z ∧ z.ram = x.ram) := by
  refine PhysicalJournal.Cert.bind (m := 9) (h.reply pc sp) ?_
  rintro z ⟨rep,_,mem⟩
  rw [← mem]
  exact ExecJournal.Checked.SlotModel.ProcessExit.exit_dispatch_tail rep
    (by rw [mem]; exact dead) (by rw [mem]; exact h.outer)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
