import Kernel.Proofs.FlowCertAdminBytes
import Kernel.Proofs.ServiceOpen
import X86Proofs.Step.Memory
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

def cqByte (words : BitVec 8) (base : Addr) (i : Nat) : UInt8 :=
  if 12 ≤ i ∧ i < 20 then storedByte base (i-12)
  else if 8 ≤ i ∧ i < 12 then storedByte (0xffffffff#32) (i-8)
  else if 6 ≤ i ∧ i < 8 then storedByte (256#16) (i-6)
  else if 5 ≤ i ∧ i < 6 then storedByte words (i-5)
  else if 2 ≤ i ∧ i < 3 then storedByte (3#8) (i-2)
  else 0

def sqByte (dir : BitVec 8) (id : BitVec 16) (base : Addr) (i : Nat) : UInt8 :=
  if 12 ≤ i ∧ i < 20 then storedByte base (i-12)
  else if 10 ≤ i ∧ i < 12 then storedByte (256#16) (i-10)
  else if 8 ≤ i ∧ i < 10 then storedByte id (i-8)
  else if 6 ≤ i ∧ i < 8 then storedByte (0x101#16) (i-6)
  else if 4 ≤ i ∧ i < 5 then storedByte dir (i-4)
  else if 2 ≤ i ∧ i < 3 then storedByte (1#8) (i-2)
  else 0

def txCqBytes := tabulateBytes 64 (cqByte 2 0x1603000)
def txSqBytes := tabulateBytes 64 (sqByte 0x20 0 0x1604000)
def rxCqBytes := tabulateBytes 64 (cqByte 4 0x1605000)
def rxSqBytes := tabulateBytes 64 (sqByte 0x40 1 0x1606000)

theorem txCqFields :
    field (wire 5 txCqBytes) 0 2 = 5 ∧ field (wire 5 txCqBytes) 3 1 = 1 ∧
    field (wire 5 txCqBytes) 2 1 = 3 ∧ field (wire 5 txCqBytes) 4 1 = 0 ∧
    field (wire 5 txCqBytes) 5 1 = 2 ∧ field (wire 5 txCqBytes) 6 2 = 256 ∧
    field (wire 5 txCqBytes) 8 4 = 0xffffffff := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,txCqBytes,tabulateGet]
  decide +kernel

theorem txCqBase : field (wire 5 txCqBytes) 12 8 = 0x1603000 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,txCqBytes,tabulateGet]
  decide +kernel

theorem txSqFields :
    field (wire 6 txSqBytes) 0 2 = 6 ∧ field (wire 6 txSqBytes) 3 1 = 1 ∧
    field (wire 6 txSqBytes) 2 1 = 1 ∧ field (wire 6 txSqBytes) 4 1 = 0x20 ∧
    field (wire 6 txSqBytes) 6 1 = 1 ∧ field (wire 6 txSqBytes) 7 1 = 1 ∧
    field (wire 6 txSqBytes) 8 2 = 0 ∧ field (wire 6 txSqBytes) 10 2 = 256 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,txSqBytes,tabulateGet]
  decide +kernel

theorem txSqBase : field (wire 6 txSqBytes) 12 8 = 0x1604000 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,txSqBytes,tabulateGet]
  decide +kernel

theorem rxCqFields :
    field (wire 7 rxCqBytes) 0 2 = 7 ∧ field (wire 7 rxCqBytes) 3 1 = 1 ∧
    field (wire 7 rxCqBytes) 2 1 = 3 ∧ field (wire 7 rxCqBytes) 4 1 = 0 ∧
    field (wire 7 rxCqBytes) 5 1 = 4 ∧ field (wire 7 rxCqBytes) 6 2 = 256 ∧
    field (wire 7 rxCqBytes) 8 4 = 0xffffffff := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,rxCqBytes,tabulateGet]
  decide +kernel

theorem rxCqBase : field (wire 7 rxCqBytes) 12 8 = 0x1605000 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,rxCqBytes,tabulateGet]
  decide +kernel

theorem rxSqFields :
    field (wire 8 rxSqBytes) 0 2 = 8 ∧ field (wire 8 rxSqBytes) 3 1 = 1 ∧
    field (wire 8 rxSqBytes) 2 1 = 1 ∧ field (wire 8 rxSqBytes) 4 1 = 0x40 ∧
    field (wire 8 rxSqBytes) 6 1 = 1 ∧ field (wire 8 rxSqBytes) 7 1 = 1 ∧
    field (wire 8 rxSqBytes) 8 2 = 1 ∧ field (wire 8 rxSqBytes) 10 2 = 256 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,rxSqBytes,tabulateGet]
  decide +kernel

theorem rxSqBase : field (wire 8 rxSqBytes) 12 8 = 0x1606000 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,rxSqBytes,tabulateGet]
  decide +kernel

end Kernel.Proofs.Direct.FlowCert
