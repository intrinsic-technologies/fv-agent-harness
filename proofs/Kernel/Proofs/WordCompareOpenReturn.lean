import Kernel.Proofs.WordCompareOpenAfter
import Kernel.Proofs.WordCompareOpenSuccess

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

local notation "lm" => KernelLinkMap.pinned
variable {x y z : View} {i k words : Nat} {rs : Regs} {r : Option Nat}
variable {p : Fin 16} {d : Fin 32}

theorem After.saved (h : After x i r y) (hi : i < 256) (before : Saved rs x.ram) :
    Saved rs y.ram := by
  obtain ⟨a,g,e⟩ := h.effect
  have start : Saved rs a.ram := by
    rw [g.ram]
    apply before.below (Mode.frame x)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    decide
  exact start.below (e.frame hi) (fun w hw => Nat.le_trans (allocator_low hi e w hw) (by decide))

def Success (rs : Regs) (x : View) (words i : Nat) (p : Fin 16) (d : Fin 32) (k : Nat)
    (z : View) : Prop :=
  ∃ y, After x i (some k) y ∧ ∃ hk : k < 128, Route.Success rs y words i p d ⟨k,hk⟩ z

def successCost (x : View) (i k : Nat) :=
  cost x + (Route.cost (output x i (some k)) i x.regs[3] x.regs[13] + 16)

def Exhausted (rs : Regs) (x : View) (i : Nat) (z : View) : Prop :=
  ∃ y, After x i none y ∧ Returned rs y z

theorem Exhausted.result (h : Exhausted rs x i z) :
    z.pc = 0x200cae ∧ z.regs[0] = -24 ∧ z.ram = output x i none := by
  obtain ⟨_,g,ret⟩ := h
  exact ⟨ret.pc,ret.ax.trans g.ax,ret.ram.trans g.ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode
