import Harness.Proofs.ProcessTransportCursorCall
import Harness.Proofs.ServiceMainMove
import Harness.Proofs.ServiceLaunchFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def History (r : KernelRun) (k stop : Nat) : Prop :=
  ∀ j, k ≤ j → j < stop → Call large r.state 0 j →
    nr r.state j ∈ [0, 1, 32, 33, 34, 35, 36]

structure Request (p : Code.Port) (s : Slot.CPU) : Prop where
  site : Http.Cpu.At s p.site
  number : gpr s 0 = p.fd
  descriptor : gpr s 7 = p.fd
  span : Window.Span Slot.pages (gpr s 6).toNat (gpr s 2).toNat
  text : p.fd = 0 → Launch.Machine.textEnd ≤ (gpr s 6).toNat

structure Retries (r : KernelRun) (start j : Nat) (s : Slot.CPU) : Prop where
  order : start ≤ j
  here : Boundary r j s
  prior : ∀ i, start ≤ i → i < j → User r.state i 0 →
    Boundary r i s ∧ ¬ Call large r.state 0 i

def Stopped (r : KernelRun) (start t : Nat) (s : Slot.CPU) : Prop :=
  ∃ j, j ≤ t ∧ Retries r start j s ∧ Away r.state 0 j t

structure Returned (r : KernelRun) (k start t l : Nat) (p : Code.Port)
    (s b : Slot.CPU) (bs : Bytes) : Prop where
  later : start < l
  bound : l ≤ t
  history : History r k l
  here : Boundary r l b
  issue : ∃ j, Retries r start j s ∧ Entered r j t s ∧ Resumed r j l
  site : Http.Cpu.At b (p.site + 2)
  trap : Code.Port.Trap (physicalEnv r k t) s b bs
  result : gpr b 0 = (r.state l).cpu.GPR[0]

def BoundaryCalls : Prop :=
  ∀ {r : KernelRun} {k start t : Nat} {p : Code.Port} {s : Slot.CPU},
    Horizon r k t → FirstUser r.state k → ViewAt r k t →
    k ≤ start → start ≤ t → History r k start → Boundary r start s → Request p s →
      Stopped r start t s ∨ ∃ l b bs, Returned r k start t l p s b bs

def LinkedCalls : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {p : Code.Port} {s : Slot.CPU},
    Horizon r k t → FirstUser r.state k → ViewAt r k t →
    History r k (k+n) → Linked r k n t cfg z s → Request p s →
      WireFromTls r t ∨ ∃ m b bs, n < m ∧ Linked r k m t cfg z b ∧
        NoSend r (k+n) (k+m) ∧ Returned r k (k+n) t (k+m) p s b bs

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
