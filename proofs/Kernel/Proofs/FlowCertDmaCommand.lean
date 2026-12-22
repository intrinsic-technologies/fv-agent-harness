import Kernel.Proofs.FlowCertAdminBytes
import Kernel.Proofs.ServiceOpen
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def hostByte (i : Nat) : UInt8 :=
  if 24 ≤ i ∧ i < 28 then storedByte 0#32 (i-24)
  else if 20 ≤ i ∧ i < 24 then storedByte 0x1608000#32 (i-20)
  else if 17 ≤ i ∧ i < 18 then storedByte 28#8 (i-17)
  else if 2 ≤ i ∧ i < 3 then storedByte 9#8 (i-2)
  else 0

def hostBytes := tabulateBytes 64 hostByte

def attributeByte (i : Nat) : UInt8 := if i = 2 then 8 else if i = 17 then 1 else 0

def queueByte (i : Nat) : UInt8 :=
  if 24 ≤ i ∧ i < 32 then storedByte 0xffffffff00000007#64 (i-24)
  else if 8 ≤ i ∧ i < 16 then storedByte 0x1609000#64 (i-8)
  else if 4 ≤ i ∧ i < 8 then storedByte 0x200#32 (i-4)
  else if 17 ≤ i ∧ i < 18 then storedByte 12#8 (i-17)
  else if 2 ≤ i ∧ i < 4 then storedByte 0x409#16 (i-2)
  else 0

def attributeBytesArray := tabulateBytes 64 attributeByte
def queueBytes := tabulateBytes 64 queueByte

theorem hostHeader :
    field (wire 0 hostBytes) 0 2 = 0 ∧ field (wire 0 hostBytes) 3 1 = 1 ∧
    field (wire 0 hostBytes) 2 1 = 9 ∧ field (wire 0 hostBytes) 16 1 = 0 ∧
    field (wire 0 hostBytes) 17 1 = 28 ∧ field (wire 0 hostBytes) 18 2 = 0 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,hostBytes,tabulateGet]
  decide +kernel

theorem hostAddress : field (wire 0 hostBytes) 20 8 = 0x1608000 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,hostBytes,tabulateGet]
  decide +kernel

theorem attributeHeader :
    field (wire 1 attributeBytesArray) 0 2 = 1 ∧ field (wire 1 attributeBytesArray) 3 1 = 1 ∧
    field (wire 1 attributeBytesArray) 2 1 = 8 ∧ field (wire 1 attributeBytesArray) 16 1 = 0 ∧
    field (wire 1 attributeBytesArray) 17 1 = 1 ∧ field (wire 1 attributeBytesArray) 18 2 = 0 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,attributeBytesArray,tabulateGet]
  decide +kernel

theorem queueFields :
    field (wire 9 queueBytes) 4 4 = 512 ∧ field (wire 9 queueBytes) 8 8 = 0x1609000 ∧
    field (wire 9 queueBytes) 24 4 = 7 ∧ field (wire 9 queueBytes) 28 4 = 0xffffffff := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,queueBytes,tabulateGet]
  decide +kernel

theorem queueHeader :
    field (wire 9 queueBytes) 0 2 = 9 ∧ field (wire 9 queueBytes) 3 1 = 5 ∧
    field (wire 9 queueBytes) 2 1 = 9 ∧ field (wire 9 queueBytes) 16 1 = 0 ∧
    field (wire 9 queueBytes) 17 1 = 12 ∧ field (wire 9 queueBytes) 18 2 = 0 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,queueBytes,tabulateGet]
  decide +kernel

variable {cfg : Ena.Config} {m : Ram}

theorem hostCommandBody (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat)
    (valid : hostValid cfg s.ram 0x1608000 = true) :
    adminCommand s (wire 0 hostBytes) out =
      (withCtrl s {s.nic.ctrl with hostSet := true}, 0) := by
  obtain ⟨_,_,op,res,feature,tail⟩ := hostHeader
  simp only [adminCommand,op,res,feature,tail,hostAddress,valid]
  rfl

theorem attributesBody (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat) :
    adminCommand s (wire 1 attributeBytesArray) out =
      let mask := if s.nic.ctrl.hostSet then 0x14205df6 else 0x14205986
      let a := putField (putField s (out + 8) 4 1) (out + 12) 4 10
      let b := putField (putField a (out + 16) 4 mask) (out + 20) 4 0x1f
      let c := putField (putField b (out + 24) 4 48) (out + 28) 4 64
      (putField (putBytes c (out + 32) cfg.mac.toBytes) (out + 40) 4 9216, 0) := by
  obtain ⟨_,_,op,res,feature,tail⟩ := attributeHeader
  simp only [adminCommand,op,res,feature,tail]
  rfl

theorem rssCommandBody (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out : Nat)
    (valid : rssValid cfg s.ram (wire 9 queueBytes) = true) :
    adminCommand s (wire 9 queueBytes) out =
      (withCtrl s {s.nic.ctrl with rss := true}, 0) := by
  obtain ⟨_,_,op,res,feature,tail⟩ := queueHeader
  simp only [adminCommand,op,res,feature,tail,valid]
  rfl

end Kernel.Proofs.Direct.FlowCert
