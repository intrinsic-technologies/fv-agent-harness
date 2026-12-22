import Harness.Proofs.ProcessResultsWriteFileGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t : CPU} {a : Tools.Action} {pc : Nat}

def replyCode : Region :=
  ⟨0x192b,(ToolsEffects.body18a0.bytes.drop (0x192b - 0x18a0)).take (0x199b - 0x192b)⟩

theorem replyFound : replyCode.found ToolsElf.image := ToolsElf.sectionAt (by decide +kernel)

theorem Returned.start (h : Returned s a pc) : ToolsTrace.Cursor replyCode s s pc :=
  ToolsTrace.start ⟨h.site.ready,h.site.rip,wide,h.buf.image.code replyFound⟩

abbrev SafePath := ProcessTools.Path ProcessTools.OffGate

theorem guarded {c : Region} (p : ToolsTrace.LocalPath c s t)
    (away : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018d9 ∨
      0x1000018e1 < (pcAt c.base).toNat := by decide) : SafePath s t := by
  induction p with
  | nil => exact .nil _
  | @cons s t u member step _ ih =>
    refine .cons ?_ step ih
    unfold Member at member
    constructor
    · intro eq
      rw [eq] at member
      have : ToolIO.toolArgsReturnPC.toNat = 0x1000018d9 := rfl
      omega
    · intro eq
      rw [eq] at member
      have : ToolIO.dispatchPC.toNat = 0x1000018e1 := rfl
      omega

theorem routeOfPath (p : SafePath s t) : Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem forgetGuard (h : GuardedFormat) : Format := by
  intro s f a prepared tag
  obtain ⟨fail,close⟩ := h (s := s) prepared tag
  constructor
  · intro state neg
    obtain ⟨t,path,out⟩ := fail state neg
    exact ⟨t,routeOfPath path,out⟩
  · intro state code
    obtain ⟨t,path,out⟩ := close state code
    exact ⟨t,routeOfPath path,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
