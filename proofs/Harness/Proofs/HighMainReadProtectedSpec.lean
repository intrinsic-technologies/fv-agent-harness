import Harness.Proofs.HighMainReadSpec
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.ProcessServiceCallsOutput

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86.Machine (PhysicalMemory)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def BelowQuery (s u : Slot.CPU) : Prop :=
  ∀ x : BitVec 64, x.toNat < 0x100de7db0 →
    PhysicalMemory.read u.external x = PhysicalMemory.read s.external x

def ProtectedReadDispatch : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Header root s key loop → At s 0x4a20 → xs.length = 5 →
    Resident s.external (Code.headerAddress s) xs →
    ∃ t, ProtectedWalk s t ∧ BelowQuery s t ∧ Code.Parsed root t key loop (Main.parseHeader xs)

def ProtectedReadStopped : Prop :=
  ∀ {root s a b t : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs bs : Bytes}
      {env : Secure.Environment Slot.Mem},
    Code.Header root s key loop → Code.Prefix .requestHead s xs →
    Code.Port.Result env .requestHead s a b t bs → bs.length = 0 →
    ∃ u, ProtectedWalk t u ∧ u.external = t.external ∧
      Code.Cleaning root u (if (gpr b 0 == 0) && xs.isEmpty then 0 else 1)

structure ReadIssues : Prop where
  header : ∀ {root s a : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Header root s key loop → Code.Prefix .requestHead s xs →
    At a Code.Port.requestHead.site → Code.Port.Args .requestHead s a →
    HighSys.Request .requestHead a ∧ ServiceTrace.Destinations a
  body : ∀ {root s a : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {n : Nat} {xs : Bytes},
    Code.Body root s key loop n → Code.Prefix .requestData s xs →
    At a Code.Port.requestData.site → Code.Port.Args .requestData s a →
    HighSys.Request .requestData a ∧ ServiceTrace.Destinations a

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
