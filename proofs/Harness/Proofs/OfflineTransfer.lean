import Harness.Proofs.OfflinePipe
import Harness.Proofs.OfflineBuffers
import Harness.Proofs.HighMainCertSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open Kernel.Spec.Guarantees
open _root_.Harness.Proofs.Headline.Offline (Silent)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Execution (r : KernelRun) (k t : Nat) : Prop where
  horizon : Horizon r k t
  first : FirstUser r.state k
  view : ViewAt r k t
  forms : ExecutesForms r t
  calls : HighSys.BoundaryCalls
  move : HighSys.Move
  args : HighMain.PortRequest

variable {r : KernelRun} {k t j : Nat} {s : Slot.CPU} {port : Code.Port}

private theorem afterTransfer (p : Code.Port) (a : Slot.CPU) (n : Nat) :
    pcAt (p.next a n) ≠ pcAt SecureForeign.mbedtls_ssl_write.pc := by
  unfold Code.Port.next
  split
  · cases p <;> decide
  · split <;> cases p <;> decide

theorem Position.transfer (x : Position r k t j s) (exec : Execution r k t)
    (top : Http.Cpu.At s port.top) (ready : port.ready s)
    (small : port.used s < (port.limit s).toNat) (buf : Buffer port s) :
    Silent r k t ∨ ∃ l a b u bs, j < l ∧ Position r k t l u ∧
      Code.Port.Result (physicalEnv r k t) port s a b u bs := by
  obtain ⟨a,path,args,resume⟩ := exec.move top ready small
  have req := exec.args path.toAt args small buf.area buf.text
  have point : Outside a := by
    unfold Outside
    rw [path.ip]
    cases port <;> decide
  rcases x.walk exec.horizon exec.view exec.forms path.walk point with
    done | ⟨i,ji,before⟩
  · exact .inl done
  rcases before.pipe exec.horizon exec.first exec.view exec.calls req with
    done | ⟨m,b,bs,im,back,_,trap⟩
  · exact .inl done
  obtain ⟨u,steps,result⟩ := resume trap
  have last : Outside u := by
    unfold Outside
    rw [steps.ip]
    exact afterTransfer _ _ _
  rcases back.walk exec.horizon exec.view exec.forms steps.walk last with
    done | ⟨l,ml,after⟩
  · exact .inl done
  exact .inr ⟨l,a,b,u,bs,by omega,after,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
