import Harness.Proofs.ProcessResultsRunSpec
import Harness.Proofs.ResultErrorSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ResultIO (Event Row)
open ToolsEffects (body1c35 body1c35Found body1e7f body1e7fFound body2000 body2000Found)
variable {s t u origin : CPU} {a : Tools.Action} {f : Frame}

variable {pc : Nat}

theorem room (entry : Entry s f a) (sp : stackPtr t = stackPtr s) : ToolsShared.Room t := by
  have lo := entry.low
  have bounds := entry.space
  unfold StackRoom at bounds
  rw [ToolsShared.Room,sp]
  omega

theorem pushRoom (image : Loaded t.external) (h : ToolsShared.Room t) :
    DataWritable t (pushAddr t) 8 := by
  have low := h.push
  unfold ToolsShared.Room at h
  exact image.write (.inr (by omega))

theorem Parent.changeSite {next : Nat} (p : Parent a s t pc)
    (ready : ReadyToStep u) (ip : u.RIP = pcAt next) (mem : u.external = t.external)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5) :
    Parent a s u next := by
  refine ⟨p.toSavedSlots.trans (.same sp mem),ready,ip,p.buf.same mem,?_,?_⟩
  · rw [bp,p.bp,sp]
  · rw [mem]; exact p.path

theorem Parent.first (entry : Entry s f a) (p : Parent a s t pc) :
    ToolsArgs.CStringAt t 0x10002c0d0 a.first.bytes ∧ a.first.bytes.length ≤ 299 := by
  have good := (Tools.prepare_safe entry.prepared).first.2
  obtain ⟨_,length,_,parts⟩ := Tools.canonical good
  have clean : (0 : UInt8) ∉ a.first.bytes := by
    rw [Tools.Path.bytes,List.mem_append]
    rintro (base | tail)
    · exact (show (0 : UInt8) ∉ literal "/work" by decide) base
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp tail
    have ok := (parts x hx).2.2.1
    simp [_root_.JobChannel.Harness.text] at ok
    exact (List.mem_cons.mp mem).elim (by decide) ok.1
  have area : Area 0x10002c0d0 (a.first.bytes ++ [0]).length := by
    have start : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
    rw [List.length_append]
    exact .inl ⟨by decide,by simp only [List.length_cons,List.length_nil]; omega⟩
  exact ⟨⟨p.buf.image.bytes p.path area,clean⟩,by omega⟩

theorem saveAcross (space : StackRoom s) (prior : SavedSlots s t)
    (sp : stackPtr u = stackPtr t) (delta : Changed t.external u.external (errorFootprint t)) :
    SavedSlots s u := by
  have bounds := prior.room space
  refine prior.trans (.ofChange bounds sp delta ?_)
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold StackRoom at bounds
  unfold errorFootprint resetFields Spills SpanAt
  intros
  omega

theorem footprintBelow (h : ToolsShared.Room t) (i : Nat) (hit : errorFootprint t i) :
    i < (stackPtr t).toNat := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold errorFootprint resetFields Spills SpanAt at hit
  unfold ToolsShared.Room at h
  omega

end JobChannel.HTTPS.Agent.ProcessResults.Run
