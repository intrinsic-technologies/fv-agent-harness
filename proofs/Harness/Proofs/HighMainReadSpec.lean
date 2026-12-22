import Harness.Proofs.HighMainGuestSpec
import Harness.Proofs.HighMainSpec
import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.ServiceMainContinue

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.Headline.Transport (Socket)
open AppWalk (Resting config)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ReadStep (p : Code.Port) (s : Slot.CPU) : Prop :=
  ∃ a, CertPath s a p.site ∧ HighSys.Request p a ∧ Code.Port.Args p s a ∧
    ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {bs : Bytes},
      Code.Port.Trap env a b bs →
      ∃ u, CertPath b u (p.next s bs.length) ∧ Stable s u ∧ Code.Port.Result env p s a b u bs

def ReadHeader : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Header root s key loop → Code.Prefix .requestHead s xs → ReadStep .requestHead s

def ReadBody : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {n : Nat} {xs : Bytes},
    Code.Body root s key loop n → Code.Prefix .requestData s xs → ReadStep .requestData s

def ReadDispatch : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Header root s key loop → At s 0x4a20 → xs.length = 5 →
    Resident s.external (Code.headerAddress s) xs →
    ∃ t, CertWalk s t ∧ Stable s t ∧ Code.Parsed root t key loop (Main.parseHeader xs)

def ReadStopped : Prop :=
  ∀ {root s a b t : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs bs : Bytes}
      {env : Secure.Environment Slot.Mem},
    Code.Header root s key loop → Code.Prefix .requestHead s xs →
    Code.Port.Result env .requestHead s a b t bs → bs.length = 0 →
    ∃ u, CertPath t u 0x4bd3 ∧ Code.Cleaning root u (if (gpr b 0 == 0) && xs.isEmpty then 0 else 1)

def Read : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU} {loop : Main.Loop},
    Run r k t → Linked r k n t (config r k) z s → Resting r k z s →
    Code.Header root s (Main.bootKey r k) loop → Code.Prefix .requestHead s [] →
    Next r k n t z fun u => Resting r k z u ∧
      ∃ xs : Bytes, Code.Body root u (Main.bootKey r k) loop xs.length ∧ At u 0x4a88 ∧
        Resident u.external (Code.Port.requestData.base u) xs ∧ gpr u 13 = 1

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
