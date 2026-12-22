import Kernel.Proofs.ConsoleRunTx
import Kernel.Proofs.PrepCopyGuard

noncomputable section

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Report

def Literal (a : Addr) (bytes : List UInt8) : Prop :=
  0x20c3d6 ≤ a.toNat ∧ a.toNat + bytes.length ≤ 0x20c578 ∧
    (List.range bytes.length).map (fun i => pinnedByte (a.toNat-0x1ff000+i)) = bytes

instance (a : Addr) (bytes : List UInt8) : Decidable (Literal a bytes) := by
  unfold Literal
  infer_instance

def banner := "FV metal c6i hv=".toUTF8.data.toList
def platform := (" RAM=1+252GiB modules=normalized\r\n" ++
    "PCI 2e:01.0 30:00.0 a8000000 a8004000 22fffd000000 c1:00.0 ea600000\r\n" ++
    "filter hex ").toUTF8.data.toList
def arrow := " -> ".toUTF8.data.toList
def submitted := "\r\nENA submitted hex=".toUTF8.data.toList
def enabled := " online link observed RX=32 SQ/CQ TX=0/0 RX=0/1 db=1040/1044".toUTF8.data.toList
def disabled := " offline".toUTF8.data.toList
def marker := "\r\nBOOT LOG END\r\n".toUTF8.data.toList

theorem banner_rom : Literal 0x20c479 banner := by decide +kernel
theorem platform_rom : Literal 0x20c3f0 platform := by decide +kernel
theorem arrow_rom : Literal 0x20c4fe arrow := by decide +kernel
theorem submitted_rom : Literal 0x20c503 submitted := by decide +kernel
theorem enabled_rom : Literal 0x20c4a1 enabled := by decide +kernel
theorem disabled_rom : Literal 0x20c498 disabled := by decide +kernel
theorem marker_rom : Literal 0x20c4de marker := by decide +kernel

variable {a : Addr} {bytes : List UInt8} {m t : Ram} {i : Nat}

theorem Literal.inside (h : Literal a bytes) : Inside inRO a bytes.length := by
  obtain ⟨lo,hi,_⟩ := h
  refine ⟨by omega,by omega,?_⟩
  intro p hlo hhi
  unfold inRO
  omega

theorem Literal.read [NetworkConfig] (h : Literal a bytes) (im : Immutable m) (j : Nat) (hj : j < bytes.length) :
    peek m (a + bump j) = some bytes[j] := by
  obtain ⟨lo,hi,eq⟩ := h
  have get := congrArg (fun bs : List UInt8 => bs[j]?) eq
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hj : j < (List.range bytes.length).length),
    List.getElem_range,Option.map_some,List.getElem?_eq_getElem hj,Option.some.injEq] at get
  have raw := peek_window (r := m) (a := a.toNat) (n := bytes.length)
    (by omega) (by omega) (fun p x y => im p (.inr ⟨by omega,by omega⟩)) j hj
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at raw
  rw [ofFile_fixed (a.toNat - 0x1ff000 + j) (by unfold configurable filterOffset; omega)] at raw
  rw [← get]
  exact raw

theorem Literal.buffer [NetworkConfig] (h : Literal a bytes) (im : Immutable m) (fit : i+bytes.length ≤ 280)
    (copy : PrepCopy.Copied m t (Tx.atByte i) a bytes.length) : Tx.Buffer i bytes t := by
  refine ⟨fit,?_⟩
  intro j hj
  have addr : Tx.atByte (i+j) = Tx.atByte i + bump j := by
    rw [Tx.atByte,Tx.atByte,BitVec.add_assoc,bump_add]
  rw [addr,memLoad_8]
  change ((peek t (Tx.atByte i + bump j)).getD 0).toBitVec = _
  rw [copy j hj,h.read im j hj]
  rfl

end Report

theorem Tx.Buffer.append {i : Nat} {m : Ram} {xs ys : List UInt8}
    (h : Tx.Buffer i xs m) (rest : Tx.Buffer (i+xs.length) ys m) :
    Tx.Buffer i (xs ++ ys) m := by
  have size := rest.1
  refine ⟨by rw [List.length_append,← Nat.add_assoc]; exact size,?_⟩
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]
    exact h.2 j lt
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hj
    rw [show i+j = i+xs.length+(j-xs.length) by omega]
    exact rest.2 _ (by omega)

end Kernel.Proofs.Direct.Console
