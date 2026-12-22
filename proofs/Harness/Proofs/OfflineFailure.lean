import Harness.Proofs.OfflineLoops
import Harness.Proofs.HighMainRejectSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open _root_.Harness.Proofs.Headline.Offline (Silent)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure FailurePaths : Prop where
  reject : HighMain.RejectStart
  invalid : HighMain.InvalidStart
  back : HighMain.FailureBack
  leave : HighMain.Leave

variable {r : KernelRun} {k t j : Nat} {root s u o : Slot.CPU} {ret rc : Nat}

theorem Position.cleanup (x : Position r k t j s) (exec : Execution r k t)
    (paths : FailurePaths) (path : CertWalk s u) (clean : Code.Cleaning root u rc) :
    Silent r k t := by
  obtain ⟨v,leave,exit⟩ := paths.leave clean
  have last : Outside v := by
    unfold Outside
    rw [exit.site.ip]
    decide
  rcases x.walk exec.horizon exec.view exec.forms (path.join leave) last with
    done | ⟨_,_,ended⟩
  · exact done
  · exact ended.exit exec.horizon exec.view exit

theorem Position.failure (x : Position r k t j s) (exec : Execution r k t)
    (paths : FailurePaths) (bound : (stackPtr s).toNat + 40 ≤ 0x103ff0000)
    (path : CertWalk s u) (send : Code.Failure.Sending root s o u ret) :
    Silent r k t := by
  have last : Outside u := by
    unfold Outside
    rw [send.here.ip]
    decide
  rcases x.walk exec.horizon exec.view exec.forms path last with
    done | ⟨_,_,start⟩
  · exact done
  rcases sendFailure exec bound start send with done | ⟨_,_,stop,caller,here⟩
  · exact done
  obtain ⟨_,walk,clean⟩ := paths.back caller here
  exact stop.cleanup exec paths walk clean

theorem Position.invalid (x : Position r k t j s) (exec : Execution r k t)
    (paths : FailurePaths) {book : History.State}
    (ctx : Code.Context root s none book) (here : Http.Cpu.At s 0x4bfd) :
    Silent r k t := by
  obtain ⟨_,_,walk,send,_⟩ := paths.invalid ctx here
  exact x.failure exec paths ctx.stack.2 walk send

theorem Position.rejected (x : Position r k t j s) (exec : Execution r k t)
    (paths : FailurePaths) (h : Code.Rejected root s none) : Silent r k t := by
  obtain ⟨_,_,walk,send,_⟩ := paths.reject h
  obtain ⟨_,ctx,_⟩ := h
  exact x.failure exec paths ctx.stack.2 walk send

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
