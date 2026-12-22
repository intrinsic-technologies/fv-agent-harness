import Harness.Spec.Service.Security
import Harness.Spec.Service.Slot
import Harness.Proofs.MachineBridge
import Harness.Proofs.ServiceStepsIssue
import Harness.Proofs.ServiceHistoryAdmission
import Harness.Proofs.ServiceHistoryDelivery
import Harness.Proofs.ServiceStepsBoot
import Harness.Proofs.ServiceStepsSlot
import Harness.Proofs.ServiceStepsPhysical
import Harness.Spec.Service.Main
import Harness.Proofs.ServiceStepsFlow
import Harness.Proofs.ServiceHistoryMatch
import Harness.Proofs.ServiceHistoryReply
import Harness.Spec.Service.MainHeader
import Harness.Proofs.PipeCallEvents
import Harness.Proofs.ServiceKeyFailure
import Harness.Proofs.ServiceKeyReadAccess
import Harness.Proofs.ServiceDecodeQuote
import Harness.Proofs.ServiceHistoryDeliveryCall
import Harness.Proofs.ServiceStepsSignals
import Harness.Proofs.IrqReleaseErasedBoot
import Harness.Proofs.IrqErasedCopies
import Harness.Proofs.IrqErasedPipes
import Harness.Proofs.ToolsSharedIO
import Harness.Proofs.ServiceHttpMachine
import Harness.Proofs.ServiceDecode
import Harness.Proofs.SpecBridge.Controller

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.SpecBridge.ServiceSecurity

open X86 X86.Machine X86.Helpers
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PageTable Kernel.Spec.Machine
open JobChannel (Bytes le32)
open JobChannel.Startup
open JobChannel.HTTPS.Agent
open Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity

section Primitives

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem serviceAtOffset_eq :
    Harness.Spec.Images.Service.atOffset = ServiceElf.atOffset := rfl

theorem hostBytes_eq : hostBytes = ServiceElf.Secure.host := rfl

theorem alpnBytes_eq : alpnBytes = ServiceElf.Secure.alpn := rfl

theorem root1Bytes_eq : root1Bytes = ServiceElf.Secure.root1 := by
  have hlen : root1Bytes.length = ServiceElf.Secure.root1.length := by
    change 1371 = ServiceElf.Secure.root1.length
    decide
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hpin := ServiceElf.Secure.root1_pin.2.2 ⟨i, hi2⟩
  simp only [root1Bytes, List.getElem_map, List.getElem_range]
  rw [serviceAtOffset_eq, show 0x28900 + i = 0x1000 + (0x27900 + i) by omega]
  exact hpin

theorem root4Bytes_eq : root4Bytes = ServiceElf.Secure.root4 := rfl

theorem slotReadable_iff (s : SlotCPU) (x : Word) (n : Nat) :
    SlotReadable s x n ↔ X86Proofs.DataReadable s x n :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.low, h.mem⟩⟩

theorem byteSource_iff (s : SlotCPU) (x : Word) (bs : Bytes) :
    ByteSource s x bs ↔ JobChannel.Broker.Linked.Binary.ByteSource s x bs :=
  ⟨fun h => ⟨fun i hi => (slotReadable_iff ..).mp (h.read i hi), h.data⟩,
   fun h => ⟨fun i hi => (slotReadable_iff ..).mpr (h.read i hi), h.data⟩⟩

theorem tableWord_iff (s : SlotCPU) (x val : Word) :
    TableWord s x val ↔ ServiceElf.Secure.TableWord s x val :=
  ⟨fun h => ⟨(slotReadable_iff ..).mp h.1, h.2⟩,
   fun h => ⟨(slotReadable_iff ..).mpr h.1, h.2⟩⟩

theorem cStringAt_iff (s : SlotCPU) (x : Word) (bs : Bytes) :
    CStringAt s x bs ↔ ToolsArgs.CStringAt s x bs :=
  ⟨fun h => ⟨(byteSource_iff ..).mp h.src, h.clean⟩,
   fun h => ⟨(byteSource_iff ..).mpr h.src, h.clean⟩⟩

end Primitives

section StartAndABI

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def setupOpOfProof : ServiceElf.Secure.SetupOp → SetupOp
  | .arena => .arena | .stream => .stream | .config => .config | .roots => .roots
  | .crypto => .crypto | .defaults => .defaults | .r1 => .r1 | .r4 => .r4
  | .auth => .auth | .chain => .chain | .rng => .rng | .protocols => .protocols
  | .setup => .setup | .hostname => .hostname | .bio => .bio | .network => .network
  | .connect => .connect | .handshake => .handshake | .verify => .verify
  | .peer => .peer | .negotiated => .negotiated

theorem setupOp_input_iff_of (op : ServiceElf.Secure.SetupOp) (s : SlotCPU) :
    (setupOpOfProof op).input s ↔ op.input s := by
  cases op with
  | r1 =>
    simp only [setupOpOfProof, SetupOp.input, ServiceElf.Secure.SetupOp.input, root1Bytes_eq, byteSource_iff]
    exact Iff.rfl
  | r4 =>
    simp only [setupOpOfProof, SetupOp.input, ServiceElf.Secure.SetupOp.input, root4Bytes_eq, byteSource_iff]
    exact Iff.rfl
  | protocols =>
    simp only [setupOpOfProof, SetupOp.input, ServiceElf.Secure.SetupOp.input, tableWord_iff, byteSource_iff, alpnBytes_eq]
    exact Iff.rfl
  | hostname =>
    simp only [setupOpOfProof, SetupOp.input, ServiceElf.Secure.SetupOp.input, byteSource_iff, hostBytes_eq]
    exact Iff.rfl
  | network =>
    simp only [setupOpOfProof, SetupOp.input, ServiceElf.Secure.SetupOp.input, NetDestination,
      ServiceElf.Secure.Destination, byteSource_iff]
    exact Iff.rfl
  | _ => exact Iff.rfl

theorem setupOp_success_iff_of (op : ServiceElf.Secure.SetupOp) (t : SlotCPU) :
    (setupOpOfProof op).success t ↔ op.success t := by
  cases op with
  | negotiated =>
    simp only [setupOpOfProof, SetupOp.success, ServiceElf.Secure.SetupOp.success, byteSource_iff, alpnBytes_eq]
    exact Iff.rfl
  | _ => exact Iff.rfl

theorem writeArgs_iff (s : SlotCPU) (chunk : Bytes) :
    WriteArgs s chunk ↔ ServiceElf.Secure.WriteArgs s chunk :=
  ⟨fun h => ⟨h.stream, (byteSource_iff ..).mp h.bytes, h.size, h.bound⟩,
   fun h => ⟨h.stream, (byteSource_iff ..).mpr h.bytes, h.size, h.bound⟩⟩

end StartAndABI

end Harness.Proofs.SpecBridge.ServiceSecurity
