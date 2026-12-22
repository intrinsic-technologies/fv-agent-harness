import Harness.Proofs.ProcessTransportCheck
import Harness.Proofs.ProcessTransportFailure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j n lo hi : Nat}
    {vs : List Word} {f : ByteArray}

theorem TxFrame.leave [StackModel σ] (q : TxFrame s t i n (pcAt j :: vs) f)
    (p : At u 0x736) (sp : stackPtr u = stackPtr t)
    (d : Binary.Change t u lo hi) (below : hi ≤ Binary.floor)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ v, Fr v j 0 vs ∧ CertWalk u v ∧ Kept s v ∧
      stackPtr v = stackPtr s + 8 ∧ gpr v 0 = gpr u 0 ∧ v.external = u.external := by
  have high := q.frame.bank.free.low
  have depth := q.sp
  have stack : Fr u 0x736 (n+8) [] :=
    ⟨p.mapped,p.wide,p.ready,p.ip,q.frame.bank.next sp d (by omega)⟩
  have frame := q.upper.move d (by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
    change _ ≤ (stackPtr s).toNat - 48
    omega)
  exact sendExit stack frame (by rw [sp]; exact depth) limit safe

theorem GlobalAccess.counter {x : Word} (a : GlobalAccess s) (area : NetRange x 8) :
    CounterAccess s x := ⟨a.write area,a.rmw area⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
