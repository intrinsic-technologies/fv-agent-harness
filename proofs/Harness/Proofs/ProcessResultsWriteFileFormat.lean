import Harness.Proofs.ProcessResultsWriteFileMessage
import Harness.Proofs.ProcessResultsEditGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t : CPU} {a : Tools.Action} {f : Frame} {pc : Nat} {xs : Bytes}

theorem Progress.saved (p : Progress s t pc xs) (space : StackRoom s) : SavedSlots s t := by
  refine .ofChange space p.sp p.frame ?_
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold StackRoom at space
  unfold libraryWrites Spills SpanAt
  intros
  omega

theorem Progress.fileName (p : Progress s t pc xs) (h : Returned s a 0x1956)
    (size : a.first.bytes.length ≤ 255) :
    Resident t.external 0x10002c0d0 (a.first.bytes ++ [0]) := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have start : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have low := h.low
  have bound : (a.first.bytes ++ [0]).length ≤ 256 := by
    rw [List.length_append,List.length_singleton]
    omega
  exact p.frame.bytes h.path (by omega) (by unfold libraryWrites Spills SpanAt; intros; omega)

theorem changed (dec : Decimal.GuardedSigned) (tail : Edit.GuardedTail)
    (prepared : Tools.prepare f = some a) (tag : a.tool = .writeFile)
    (h : Returned s a 0x1956) (count : (gpr s 14).toInt = a.value.length) :
    ∃ t, SafePath s t ∧ Output s t (ResultIO.formatted a .changed) := by
  obtain ⟨b,p,rbx,src⟩ := message dec h count
  have size := (Tools.prepare_safe prepared).first.2.1
  have start : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have bound := noticeSize count
  have site : Binary.Site ToolsEffects.body1b4c b 0x1c22 :=
    ⟨p.site.ready,p.site.rip,wide,p.buf.image.code ToolsEffects.body1b4cFound⟩
  obtain ⟨t,run,out⟩ := tail site p.buf p.room rbx src
    (by omega) (Or.inr (by omega)) (p.fileName h size) (pathClean prepared)
    bound.1 (by omega) (by omega)
  simp only [ResultIO.formatted,tag]
  exact ⟨t,p.path.join run,out.earlier (p.saved h.space)⟩

theorem guardedFormat (dec : Decimal.GuardedSigned) (tail : Edit.GuardedTail)
    (fail : Stat.GuardedAt207d) : GuardedFormat := by
  intro s f a prepared tag
  refine ⟨failedOpen fail prepared,?_⟩
  intro h value
  rcases value with neg | count
  · rw [afterClose,ite_eq_left neg]
    exact failedWrite fail prepared h neg
  · rw [afterClose,ite_eq_right (by omega)]
    exact changed dec tail prepared tag h count

theorem format (dec : Decimal.GuardedSigned) (tail : Edit.GuardedTail)
    (fail : Stat.GuardedAt207d) : Format :=
  forgetGuard (guardedFormat dec tail fail)

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
