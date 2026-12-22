import Harness.Proofs.OfflineClock
import Harness.Proofs.HighMainGuestSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open _root_.Harness.Proofs.Headline.Offline (Silent)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t j : Nat} {s root : Slot.CPU}
  {loop : Main.Loop} {xs : Bytes}

theorem Position.reject (x : Position r k t j s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (clock : HighMain.RequestClock)
    (body : Code.Body root s none loop xs.length) (here : Http.Cpu.At s 0x4a88)
    (data : Resident s.external (Code.Port.requestData.base s) xs) (status : gpr s 13 = 1) :
    Silent r k t ∨ ∃ l u, j < l ∧ Position r k t l u ∧ Code.Rejected root u none := by
  obtain ⟨a,b,c,save,call,after⟩ := clock body here data status
  have outside : Outside c := by
    unfold Outside
    rw [call.request.pos.ip]
    decide
  rcases x.walk p view forms (save.join call.cert) outside with
    done | ⟨i,ji,issue⟩
  · exact .inl done
  rcases issue.clock p view call with done | ⟨m,d,v,im,back,syscall,response⟩
  · exact .inl done
  obtain ⟨u,path,_,request,point⟩ := after (env := physicalEnv r k t) syscall response
  have reject : Http.Cpu.At u 0x4bf6 := by
    simpa only [Main.checkTime, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] using point
  have last : Outside u := by
    unfold Outside
    rw [reject.ip]
    decide
  rcases back.walk p view forms path last with done | ⟨l,ml,stop⟩
  · exact .inl done
  exact .inr ⟨l,u,by omega,stop,loop.history,request.ctx,reject,request.status⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
