import Harness.Proofs.StartupDescriptorTables
import Harness.Spec.Agent.Page

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
open Kernel.Spec.Elf

namespace Page

variable {d : ByteArray} {mac : MacAddr}

theorem fromKernel (m : MacAddr) (active : Bool) :
    startPage m active = layout absent (if active then m else zeroMac) := by
  rfl

theorem size_zeros (n : Nat) : (zeros n).size = n := Array.size_replicate ..

theorem take (d : ByteArray) (m : MacAddr) : (layout d m).extract 0 d.size = d := by
  rw [layout,ByteArray.append_assoc (a := d ++ _),ByteArray.append_assoc]
  exact ByteArray.extract_append_eq_left rfl

private theorem left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    baByte (a ++ b) i = baByte a i := by
  have lt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [baByte,baByte,dite_eq_left lt,dite_eq_left h,ByteArray.getElem_append_left h]

private theorem right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    baByte (a ++ b) i = baByte b (i-a.size) := by
  by_cases lt : i < (a ++ b).size
  · have valid : i-a.size < b.size := by rw [ByteArray.size_append] at lt; omega
    rw [baByte,baByte,dite_eq_left lt,dite_eq_left valid,ByteArray.getElem_append_right h]
  · have invalid : ¬i-a.size < b.size := by rw [ByteArray.size_append] at lt; omega
    rw [baByte,baByte,dite_eq_right lt,dite_eq_right invalid]

theorem sizePart (h : d.size ≤ 1056) : (d ++ zeros (1056-d.size)).size = 1056 := by
  rw [ByteArray.size_append,size_zeros]
  omega

theorem macAt (h : d.size ≤ 1056) : card (layout d mac) = mac := by
  have part := sizePart h
  have one (i : Nat) (l : 1056 ≤ i) (u : i < 1062) :
      baByte (layout d mac) i = baByte (octets mac) (i-1056) := by
    have end_ : (d ++ zeros (1056-d.size) ++ octets mac).size = 1062 := by
      rw [ByteArray.size_append,part]; rfl
    rw [layout,left _ _ _ (by rw [end_]; exact u),right _ _ _ (by omega),part]
  rw [card,one 1056 (by decide) (by decide),one 1057 (by decide) (by decide),
    one 1058 (by decide) (by decide),one 1059 (by decide) (by decide),
    one 1060 (by decide) (by decide),one 1061 (by decide) (by decide)]
  rfl

theorem networkOnly (m : MacAddr) :
    network (layout absent m) = m.isValidUnicast := by
  simp [network,macAt (mac := m) (d := absent) (by decide)]

end Page
end JobChannel.HTTPS.Agent
