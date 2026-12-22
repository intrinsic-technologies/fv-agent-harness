import Harness.Proofs.HighMainReplySpec
import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open History.Machine (batchPtr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedReplyCall : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {raw : Bytes},
    Code.Response root s key loop raw →
    ∃ a, ProtectedWalk s a ∧ Code.HistoryCall .receive root s a 0x2bc7 0x4aff key loop.history raw

def ProtectedReplyResult : Prop :=
  ∀ {root s a b : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {raw : Bytes}
    {v : History.State × Bytes},
    Code.Response root s key loop raw →
    Code.HistoryCall .receive root s a 0x2bc7 0x4aff key loop.history raw →
    History.Machine.Body .receive a b v →
    At b 0x4aff ∧ (dword b 2).toNat = v.2.length ∧
    ∃ x y u, CertStep b x ∧ At x 0x4b01 ∧ CertStep x y ∧
      At y (if v.2 = [] then 0x4bf6 else 0x4b07) ∧ CertWalk y u ∧ ProtectedWalk b u ∧ Stable s u ∧
      if v.2 = [] then Code.Rejected root u key else
        At u 0x4b16 ∧ Code.Output root u key (Code.updated loop v.1) ∧
        gpr u 8 = batchPtr ∧ (dword u 9).toNat = v.2.length ∧
        v.2.length ≤ 0x100000 ∧ Resident u.external batchPtr v.2

def ProtectedReplyFinish : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop},
    Code.Output root s key loop → At s 0x4b9d →
    ∃ u, ProtectedWalk s u ∧ Stable s u ∧
      if History.finished loop.history then Code.Cleaning root u 0
      else Code.Header root u key loop ∧ Code.Prefix .requestHead u []

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
