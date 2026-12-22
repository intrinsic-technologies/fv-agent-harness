import Harness.Proofs.HighResponseBranches
import Harness.Proofs.HighResponseProtectedSpec
import Harness.Proofs.HighResponseProtectWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderGuard

theorem protectedResponse (run : RunResponse (zone := DecoderScope.zone)) :
    ProtectedResponse := by
  intro s raw site args ro zero input len safe away
  letI : DecoderGuard.Guard := ⟨s,args.loaded⟩
  obtain ⟨t,done,history,path⟩ := run
    (DecoderGuard.here (s := s) rfl site) (DecoderGuard.replyArgs args)
    (DecoderGuard.constants ro) zero input len safe
  have last : ProtectedTarget t := by
    unfold ProtectedTarget
    rw [done.result.rip]
    exact ⟨away.1,away.2.1,fun eq => (away.2.2 eq).elim⟩
  exact ⟨t,DecoderGuard.done done,history,DecoderGuard.walk path done.result.ready last⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
