import Kernel.Proofs.InterruptFrameBacking
import Kernel.Proofs.InterruptFrameRead

namespace Kernel.Proofs.Direct.InterruptFrame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {b : X86.State Ram} {m n : Ram} {p : Addr}

private theorem slot_byte {a x : Addr} (slot : ∀ {m}, Saved b m → WordAt m a x)
    (hp : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8) :
    ∃ y, ∀ {m}, Saved b m → peek m p = some y := by
  let i := p.toNat - a.toNat
  have hi : i < 8 := by unfold i; omega
  have eq : a + BitVec.ofNat 64 i = p := by
    have hs : a.toNat + i = p.toNat := Nat.add_sub_cancel' hp.1
    rw [addr_eq,addr_sum _ _ (by rw [hs]; exact p.isLt)]
    exact hs
  refine ⟨octet x i,?_⟩
  intro m h
  have val := slot h i hi
  rw [eq] at val
  exact val

theorem saved_byte (b : X86.State Ram) (hp : NmiFrameBytes awsInterruptProfile p) :
    ∃ y, ∀ {m}, Saved b m → peek m p = some y := by
  rw [inside] at hp
  by_cases rip : p.toNat < 0x1208fe0
  · exact slot_byte Saved.rip (by change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1208fe0; omega)
  by_cases cs : p.toNat < 0x1208fe8
  · exact slot_byte Saved.cs (by change 0x1208fe0 ≤ p.toNat ∧ p.toNat < 0x1208fe8; omega)
  by_cases flags : p.toNat < 0x1208ff0
  · exact slot_byte Saved.flags
      (by change 0x1208fe8 ≤ p.toNat ∧ p.toNat < 0x1208ff0; omega)
  by_cases rsp : p.toNat < 0x1208ff8
  · exact slot_byte Saved.rsp (by change 0x1208ff0 ≤ p.toNat ∧ p.toNat < 0x1208ff8; omega)
  exact slot_byte Saved.ss (by change 0x1208ff8 ≤ p.toNat ∧ p.toNat < 0x1209000; omega)

theorem Saved.agree (left : Saved b m) (right : Saved b n) :
    AgreeOn (NmiFrameBytes awsInterruptProfile) m n := by
  intro p hp
  obtain ⟨_,byte⟩ := saved_byte b hp
  exact (byte left).trans (byte right).symm

theorem Saved.backed (h : Saved b m) : Backed m := by
  intro p hp
  obtain ⟨_,byte⟩ := saved_byte b hp
  rw [byte h]
  rfl

theorem pushed_with_ram (b : X86.State Ram) (u : Uart.Bus) (other : Ram) :
    pushed {b with external := other} u = pushed b u := rfl

theorem saved_raised (sig : Option AsyncSignal) (x : PlatformState) :
    Saved (raiseSignal sig x).cpu m ↔ Saved x.cpu m := by
  rcases sig with _ | (_ | _) <;> constructor <;> intro h <;>
    exact ⟨h.rip,h.cs,h.flags,h.rsp,h.ss⟩

theorem pushed_agree {S : Addr → Prop} (b : X86.State Ram) (u v : Uart.Bus)
    (agree : AgreeOutside S u.ram v.ram) :
    AgreeOutside S (pushed b u).ram (pushed b v).ram := by
  intro p hp
  by_cases hit : NmiFrameBytes awsInterruptProfile p
  · exact (saved b u).agree (saved b v) p hit
  · exact ((frame b u) p hit).trans ((agree p hp).trans ((frame b v) p hit).symm)

theorem nic_frame (hw : valid w) (b : X86.State Ram) (u : Uart.Bus) :
    Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.ram (pushed b u).ram :=
  (frame b u).mono fun _ hp hit => off_nic hw hit hp

theorem page_frame (b : X86.State Ram) (u : Uart.Bus) :
    Frame BootPT.area u.ram (pushed b u).ram := by
  apply (frame b u).mono
  intro p hp
  unfold BootPT.area at hp
  rw [inside]
  omega

theorem pushed_core [inst : Bindings] {s : BusCpu} (hc : EntryCore inst s) (b : X86.State Ram) :
    EntryCore inst {s with external := pushed b s.external} :=
  hc.transfer rfl (page_frame b s.external)

end Kernel.Proofs.Direct.InterruptFrame
