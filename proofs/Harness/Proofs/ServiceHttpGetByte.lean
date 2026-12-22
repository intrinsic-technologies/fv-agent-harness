import Harness.Proofs.ServiceHttpLineTest

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Point Environment Mixed MbedTlsContract globalEnd dataStart)
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs ys : Bytes} {vs : List Word}
    {i j k n lo hi : Nat} {byte : Option UInt8} {env : Environment σ}

def metaCount (s : X86.State σ) := (memLoad s.external metaPtr 32).toNat

theorem keepAhead (r : ReadAhead s xs) (ch : Binary.Change s t lo hi)
    (high : endPtr.toNat+4 ≤ lo) (small : lo ≤ 2^64) : ReadAhead t xs := by
  have eq : current t = current s :=
    loadBefore ch _ _ (Nat.le_trans (by decide) high) small
  rw [ReadAhead,eq]
  exact r.move ch high small

theorem pointNext (p : Point s i n vs) (a : At t j)
    (ch : Binary.Change s t lo hi) (lim : hi ≤ (stackPtr s).toNat)
    (sp : stackPtr t = stackPtr s) : Point t j n vs :=
  ⟨⟨a.mapped,p.wide,a.ready,a.ip,p.bank.next sp ch lim⟩,by rw [sp]; exact p.high,p.acc.next ch⟩

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
