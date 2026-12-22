import Harness.Proofs.OfflineTransfer
import Harness.Proofs.OfflineRequest
import Harness.Proofs.ServiceStepsIssue

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open _root_.Harness.Proofs.Headline.Offline (Silent)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat} {root origin o : Slot.CPU}
  {loop : Main.Loop} {n ret : Nat}

theorem receiveBody (exec : Execution r k t) (clock : HighMain.RequestClock)
    {j : Nat} {s : Slot.CPU} {xs : Bytes}
    (x : Position r k t j s) (body : Code.Body root s none loop n)
    (buf : Code.Prefix .requestData s xs) :
    Silent r k t ∨ ∃ l u, Position r k t l u ∧
      (Code.Cleaning root u 1 ∨ Code.Rejected root u none) := by
  rcases x.transfer exec buf.top body.cap buf.small (bodyBuffer body) with
    done | ⟨i,a,b,u,bs,_,after,result⟩
  · exact .inl done
  have next := body.read result buf.small
  have status := result.status rfl
  by_cases bad : bs.length = 0
  · exact .inr ⟨i,u,after,.inl (next.ctx.cleanup (result.error bad).1 (n := 1) status)⟩
  have bound : (Code.Port.requestData.limit s).toNat = n := body.len
  have lt : xs.length < n := by rw [buf.index,←bound]; exact buf.small
  by_cases more : (xs ++ bs).length < n
  · exact receiveBody exec clock after next
      (buf.more result bad rfl body.safe (by rw [bound]; exact more))
  obtain ⟨here,len,data⟩ := buf.done result bad rfl body.safe (by rw [bound]; exact more)
  have eq := len.trans bound
  have sized : Code.Body root u none loop (xs ++ bs).length := eq.symm ▸ next
  rcases after.reject exec.horizon exec.view exec.forms clock sized here data status with
    done | ⟨l,v,_,arrived,rejected⟩
  · exact .inl done
  exact .inr ⟨l,v,arrived,.inr rejected⟩
termination_by n - xs.length
decreasing_by rw [List.length_append]; omega

theorem sendFailure (exec : Execution r k t)
    (bound : (stackPtr origin).toNat + 40 ≤ 0x103ff0000)
    {j : Nat} {s : Slot.CPU} (x : Position r k t j s)
    (send : Code.Failure.Sending root origin o s ret) :
    Silent r k t ∨ ∃ l u, Position r k t l u ∧
      Code.Failure.Caller root origin o u ret ∧ Http.Cpu.At u 0x4c68 := by
  rcases x.transfer exec send.here send.ready send.lt (failureBuffer send bound) with
    done | ⟨i,a,b,u,bs,_,after,result⟩
  · exact .inl done
  have back := send.toCaller.next result
  by_cases bad : bs.length = 0
  · exact .inr ⟨i,u,after,back,(result.error bad).1⟩
  have used := result.used
  have len := back.pending.le
  by_cases more : Code.Port.failure.used u < 5
  · have again : Code.Failure.Sending root origin o u ret :=
      ⟨back,result.more bad more,result.ready,more⟩
    exact sendFailure exec bound after again
  exact .inr ⟨i,u,after,back,result.complete bad (by change _ = 5; omega)⟩
termination_by 5 - Code.Port.failure.used s
decreasing_by omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
