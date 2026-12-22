import Harness.Proofs.ProcessResultsAssembly
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessTools
open _root_.JobChannel.Harness

structure BeforeInvoke (s : CPU) (f : Frame) : Prop where
  ready : ReadyToStep s
  ip : s.RIP = pcAt 0x1b9
  buf : PartialReply s []
  sp : stackPtr s = 0x103feff80
  bp : gpr s 5 = 0x103feffb0
  cap : gpr s 13 = 4096
  flag : gpr s 14 = 1
  tag : (dword s 7).toNat = f.tag.toNat
  len : (dword s 6).toNat = f.body.length
  size : f.body.length ≤ argsMax
  input : Resident s.external 0x10001c0d0 f.body

structure AtInvoke (s t : CPU) (f : Frame) : Prop where
  path : ProcessTools.Path OffGate s t
  setup : AtSetup t f
  sp : stackPtr t = 0x103fefeb0
  bp : gpr t 5 = 0x103feff70
  buf : PartialReply t []
  caller : Caller s t
  args : memLoad t.external 0x103feff50 64 = gpr s 12
  changed : Changed s.external t.external (SpanAt 0x103feff48 56)

def Prologue : Prop := ∀ {s f}, BeforeInvoke s f → ∃ t, AtInvoke s t f

end JobChannel.HTTPS.Agent.ProcessResults
