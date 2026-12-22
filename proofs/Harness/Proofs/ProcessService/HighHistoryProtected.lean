import Harness.Proofs.ProcessService.HighHistory
import Harness.Proofs.ProcessService.HighHistoryProtectedSpec
import Harness.Proofs.HighResponseProtectWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

@[instance_reducible] private def guardOfHistory {s : Slot.CPU} (args : HistoryArgs s) : DecoderGuard.Guard :=
  ⟨s,args.loaded⟩

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderGuard

theorem protectedHistory : ProtectedHistory := by
  intro s raw pair data ok site args input len target
  obtain ⟨answer,a,stop,chunks,_,_,frag,_,retained⟩ := data ok
  letI : DecoderGuard.Guard := guardOfHistory args
  obtain ⟨t,done,path⟩ := Checked.History.direct_history (DecoderGuard.here (s := s) (by rfl) site)
    (DecoderGuard.histArgs args) retained input len (by rw [target]; decide)
  have last : ProtectedTarget t := by
    unfold ProtectedTarget
    rw [done.result.rip,target]
    exact ⟨by decide,by decide,fun h => False.elim ((by decide : pcAt 0x2f06 ≠ pcAt 0x18cc) h)⟩
  rw [frag]
  simp only [historyResult,true_and] at done
  have protectedPath := DecoderGuard.walk path done.result.ready last
  rcases done with ⟨result,delta,bytes,size,kept⟩
  letI : MemoryModel Slot.Mem := Virtual.fetch
  letI : DataModel Slot.Mem := Virtual.dataModel
  exact ⟨t,⟨DecoderGuard.back result,DecoderGuard.changed delta,bytes,size,kept⟩,protectedPath⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
