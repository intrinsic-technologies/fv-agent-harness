import Harness.Proofs.HighMainBootPageSpec
import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup JobChannel.CoreTransfer
open X86Proofs Http.Cpu
open Slot.ProcessLaunch (ServiceGuest)
open Launch.Machine (srcEnd dstAddr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedClock : Prop :=
  ∀ {s : Slot.CPU} {i j : Nat},
    (i = 0x49bb ∧ j = 0x49c0 ∨ i = 0x4a90 ∧ j = 0x4a95) →
    Saved s i 6 [] → srcEnd + 48 ≤ (stackPtr s).toNat →
    ∃ x a, CertClockCall s x a j ∧ ProtectedWalk s a ∧
      ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {v : Clock.Reading},
        env.syscall a b → Clock.Response a b v →
        ∃ t, CertClockBack env s a b t j 6 [] v ∧ ProtectedWalk b t

def ProtectedBoot : Prop :=
  ∀ {r : KernelRun} {k : Nat} {s root u v : Slot.CPU},
    ServiceGuest r k s → ColdMain r k s root →
    Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3) → Code.MainEntry root u (pcAt 0x13) →
    (∀ addr, Page.parse (Slot.pageOf r k) (r.world.payload 3) = some addr →
      Resident v.external dstAddr (JobChannel.Network.Fixture.mac (Page.card (Slot.pageOf r k)))) →
    ∃ x y a : Slot.CPU, ProtectedWalk v a ∧ CertClockCall x y a 0x49c0 ∧
      srcEnd + 48 ≤ (stackPtr x).toNat ∧
      ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {value : Clock.Reading},
        env.syscall a b → Clock.Response a b value →
        ∃ t, ProtectedWalk b t ∧
          Code.Header root t (Main.bootKey r k) (Main.start value.ns.toNat) ∧
          Code.Prefix .requestHead t [] ∧ AppWalk.Resting r k {} t ∧
          Code.Supplies root ∧ Decode.Loaded root.external ∧
          Code.FirstRead env root v t (Slot.pageOf r k) (r.world.payload 3) value

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
