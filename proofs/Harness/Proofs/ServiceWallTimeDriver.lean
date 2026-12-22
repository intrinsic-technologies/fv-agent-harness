import Harness.Proofs.ServiceWallTimeProtected
import Harness.Proofs.ServiceWallTimeClock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Driver (r : KernelRun) (k t : Nat) where
  link : Nat → Slot.CPU → Prop
  stop : Prop
  span : Nat → Nat → Prop
  join : ∀ {a b c}, span a b → span b c → span a c
  protect : Prop
  permitted : Word → Prop
  low : ∀ i, i ∈ [0xfa3, 0x12a6, 0xfa8] → permitted (pcAt i)
  walk : ∀ {n s u}, link n s → CertWalk s u → (protect → ProtectedWalk s u) →
    s.RIP ≠ pcAt 0x1a82 → permitted u.RIP →
    stop ∨ ∃ m, n ≤ m ∧ link m u ∧ span n m
  clock : ∀ {n s}, link n s → Http.Cpu.At s 0x12a6 → gpr s 0 = 32 →
    Secure.globalEnd ≤ (gpr s 6).toNat → DataWritable s (gpr s 6) 8 → DataWritable s (gpr s 6 + 8) 8 →
    stop ∨ ∃ m b value, n < m ∧ link m b ∧ (physicalEnv r k t).syscall s b ∧
      Secure.Wall.Response s b value ∧ span n m

variable {r : KernelRun} {k t : Nat}

def wireDriver (p : Horizon r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (sim : Simulates r k t)
    (cfg : FilterConfig) (z : Socket) : Driver r k t where
  link n s := Linked r k n t cfg z s
  stop := WireFromTls r t
  span a b := NoSend r (k+a) (k+b)
  join a b := a.join b
  protect := False
  permitted _ := True
  low _ _ := True.intro
  walk h path _ _ _ := h.walkQuiet p sim path
  clock h pos num _ := h.wallClock p view dispatch pos num

end JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
