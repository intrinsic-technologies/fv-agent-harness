import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessToolsParser

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t : CPU} {f : Frame} {a : Tools.Action}

theorem PartialReply.emptyMove {P : Nat → Prop} (h : PartialReply s [])
    (delta : Changed s.external t.external P)
    (clear : ∀ j, 0x10000c000 ≤ j → j < 0x10000c01c → ¬ P j) :
    PartialReply t [] := by
  have ptr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have sz : (le32 0).length = 4 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  refine ⟨delta.live h.image,?_,?_,?_,?_,?_,?_,h.bound⟩
  · exact (delta.load _ _ (by decide) (fun j _ _ => clear j (by omega) (by omega))).trans h.pointer
  · exact (delta.load _ _ (by decide) (fun j _ _ => clear j (by omega) (by omega))).trans h.count
  · exact delta.bytes h.size (by decide) (by
      simp only [List.length_nil,sz]
      intro j left right
      exact clear j (by omega) (by omega))
  · exact (delta.load _ _ (by decide) (fun j _ _ => clear j (by omega) (by omega))).trans h.cap
  · exact (delta.load _ _ (by decide) (fun j _ _ => clear j (by omega) (by omega))).trans h.clear
  · exact delta.bytes h.data (by decide) (by simp; intros; omega)

theorem Entry.ofVerdict (v : ProcessTools.Verdict s f) (parsed : Tools.prepare f = some a)
    (ready : ReadyToStep s) (ip : s.RIP = pcAt (ToolsElf.target a.tool))
    (buf : PartialReply s []) (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (space : StackRoom s) (bp : gpr s 5 = stackPtr s + 0xc0) : Entry s f a := by
  obtain ⟨first,second,value⟩ := v.result a parsed
  exact ⟨parsed,v.len,ready,ip,buf,low,space,bp,v.tag,first,second,value⟩

end JobChannel.HTTPS.Agent.ProcessResults
