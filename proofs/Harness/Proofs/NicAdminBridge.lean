import Harness.Proofs.NicAdminSubmit
import Harness.Proofs.NicCompleteTx
import Harness.Proofs.SysNetTx

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Low.NicAdmin
open Harness.Spec.Runtime Kernel.Spec Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
open Pipes Loop NicSys
variable {r : KernelRun} {k : Nat} {root sp ret len buf : Word}
variable {slot : Fin 16} {cfg : FilterConfig}

theorem shutdownAdmin (o : Ordinary r) (env : Env r root) : NicDone.AdminSubmitCb r root := by
  refine ⟨fun {_ _ _} c => admin_submit o env ?_⟩
  exact ⟨c.dest,c.ptr,c.top,c.bp,c.cmd,c.reply,c.timeout,c.polls,c.lo,c.hi,c.image⟩

theorem destroy_tx (o : Ordinary r) (env : Env r root) (done : NicDone.Env r root)
    (h : Reached r k root 0x20a050) (c : Caller r k sp ret) :
    ∃ l, Returned r k l root sp ret (R r l 0) (NicDone.DestroyMask sp) ∧
      NicDone.DestroyPath r k l root sp ∧ NicDone.Frozen r k l ∧ Confinement r k l :=
  NicDone.destroy_tx o done (shutdownAdmin o env) h c

theorem stop_device_fault (o : Ordinary r) (env : Env r root) (done : NicDone.Env r root)
    (h : Reached r k root 0x209420) (c : NicDone.StopCaller r k sp ret)
    (tx : (R r k 7).setWidth 32 ≠ 0) :
    ∃ l, NicDone.Stopped r k l root sp ret ∧ NicDone.Retired r k l root sp :=
  NicDone.stop_device_fault o done (shutdownAdmin o env) h c tx

theorem complete_tx (o : Ordinary r) (env : Env r root) (done : NicDone.Env r root)
    (h : Reached r k root 0x2095e0) (c : Caller r k sp ret)
    (di : R r k 7 = len) :
    ∃ l, Returned r k l root sp ret (R r l 0) (NicDone.CompletionMask sp) ∧
      NicDone.Outcome r k l root sp len :=
  NicDone.complete_tx o done (shutdownAdmin o env) h c di

theorem completeTxCb (o : Ordinary r) (env : Env r root) (done : NicDone.Env r root) :
    NicSys.CompleteTxCb r root :=
  NicDone.completeTxCb o done (shutdownAdmin o env)

theorem sys_net_tx (o : Ordinary r) (env : Env r root) (done : NicDone.Env r root)
    (runtime : Runtime r root) (h : Reached r k root 0x2094b0) (caller : Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : Args r k (Roles.procAddr slot) buf len)
    (cp : CopyDmaCb r root) (filter : EthFilterCb r root cfg) (budget : TxBudgetCb r root) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧
      TxAnswer r k l root sp ret slot buf len cp cfg :=
  NicSys.sys_net_tx o runtime h caller deep args cp ⟨filter,budget,completeTxCb o env done⟩

end JobChannel.HTTPS.Agent.Low.NicAdmin
