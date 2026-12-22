import Kernel.Proofs.FamilyExecCommitBreakPlan
import Kernel.Proofs.HighCopyIngressNetRxReply

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open Direct.ProcessRun (lm field field_load role_eq)
open Direct.RoleLoader (exec_stack)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule GuardBytes raxCell stateCell state_field)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {ip p : Addr} {x y z : View} {m : Ram}

theorem execImageSuccess (pc : y.pc = 0x20186c) (sp : y.regs[4] = 0x123fe50)
    (words : Direct.UserCopy.Words 0x123fe68 0x201c36 x y.ram) :
    PhysicalJournal.Cert 12 y (fun z => z.pc = 0x201c48 ∧ z.regs[4] = 0x123fea0 ∧
      z.ram = y.ram) := by
  refine PhysicalJournal.Cert.bind (m := 11) (execCommitZero pc sp) ?_
  rintro u ⟨ip,pos,zero,mem⟩
  have saved : Direct.UserCopy.Words 0x123fe68 0x201c36 x u.ram := by rw [mem]; exact words
  refine PhysicalJournal.Cert.bind (m := 2) (execCommitExit ip pos saved) fun z ret => ?_
  have ok := ret.result.trans zero
  apply AvoidCert.atPc ret.pc
  slot_avoid_step (markOther _ _ SlotModel.ProcessRun.ip201c36 rfl unchanged rfl)
    with [Direct.Form.test64]
  refine AvoidCert.jcc (markOther _ _ SlotModel.ProcessRun.ip201c39 rfl unchanged rfl)
    0x201c48 0x201c3b (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq,ok,ite_true]
  exact .done ⟨rfl,ret.sp,ret.mem.trans mem⟩

theorem ExecReplyWords.live (h : ExecReplyWords i x.ram)
    (pc : x.pc = 0x201c48) (sp : x.regs[4] = 0x123fea0)
    (run : memLoad x.ram (stateCell i) 32 = 1) :
    PhysicalJournal.Cert 25 x (fun z => AtSchedule z ∧ z.ram = memStore x.ram (raxCell i) 0#64) := by
  refine PhysicalJournal.Cert.bind (m := 14) (h.reply pc sp) ?_
  rintro z ⟨rep,zero,mem⟩
  have outer : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by rw [mem]; exact h.outer
  have live : memLoad z.ram (stateCell i) 32 = 1 := by rw [mem]; exact run
  have val : z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [zero]; decide
  apply PhysicalJournal.Cert.weaken
    (PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking rep outer live val)
  rintro q ⟨sch,ram⟩
  exact ⟨sch,by rw [ram,zero,mem]; rfl⟩

theorem ExecRestoreBytes.guard (hp : GuardBytes p) : ExecRestoreBytes i p := by
  rcases hp with cur | ⟨v,role⟩
  · exact .inl (.inl (by unfold Window at cur ⊢; omega))
  · exact .inl (.inr (.inl ⟨v,.inl role⟩))

variable [Kernel.Proofs.NetworkConfig]

theorem ExecRestoring.guards (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitEntry w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external f.cpu.external :=
  (cut.guards.trans (vec.toExecStackState.header.mono fun _ hp => ExecHeader.guard hp)).trans
    (v.frame.mono fun _ hp => ExecRestoreBytes.guard hp)

theorem ExecRestoring.runnable (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitEntry w e sig b k i ip j a) :
    memLoad f.cpu.external (stateCell i) 32 = 1 := by
  obtain ⟨_,_,_,ent,_⟩ := cut.route
  have eq : field f i lm.procStateOff = field (traceWith e sig b k) i lm.procStateOff :=
    role_eq (off := lm.procStateOff) ((v.guards vec cut).mono fun _ hp => .inr hp) i
      (by decide) (by decide)
  have value : Transport.procField lm f i 688 = 1 := eq.trans ent.origin.runnable
  rw [state_field,field_load _ _ (by decide),value]
  rfl

theorem ExecRestoring.words (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (words : ExecReplyWords i a.cpu.external) :
    ExecReplyWords i f.cpu.external ∧
      ∃ x, Direct.UserCopy.Words 0x123fe68 0x201c36 x f.cpu.external := by
  obtain ⟨_,_,mapped,fr⟩ := vec.origin
  have reply : Frame ExecReplyBytes d.cpu.external f.cpu.external := by
    apply v.frame.mono
    intro q hp
    exact .inr (.inr (by unfold ExecReplyBytes Window at hp; unfold Window; omega))
  have saved : Frame (Window 0x123fe68 56) d.cpu.external f.cpu.external := by
    apply v.frame.mono
    intro q hp
    exact .inr (.inr (by unfold Window at hp ⊢; omega))
  obtain ⟨x,_,old⟩ := mapped.words
  refine ⟨words.keep ((mapped.reply.trans ?_).trans reply),x,old.frame exec_stack.saved ?_⟩
  · exact fr.mono fun _ hp => .inl (.inr (.inr (.inr (.inl hp))))
  · exact (fr.mono (Q := Window 0x123fe68 56) fun _ hp =>
      .inl (.inr (.inr (.inr (.inr hp))))).trans saved

theorem ExecCommitted.success (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitEntry w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) :
    PhysicalJournal.Cert 37 (view f) (fun z => AtSchedule z ∧
      z.ram = memStore f.cpu.external (raxCell i) 0#64) := by
  obtain ⟨reply,_,saved⟩ := v.toExecRestoring.words vec words
  refine PhysicalJournal.Cert.bind (m := 25) (execImageSuccess v.pc v.sp saved) ?_
  rintro z ⟨pc,sp,mem⟩
  have eq : z.ram = f.cpu.external := mem
  have stack : ExecReplyWords i z.ram := by rw [eq]; exact reply
  rw [← eq]
  exact stack.live pc sp (by rw [eq]; exact v.toExecRestoring.runnable vec cut)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
