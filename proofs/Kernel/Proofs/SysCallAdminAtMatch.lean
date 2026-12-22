import Kernel.Proofs.NetRunDestroyCall

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.Destroy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {c : DestroyCommand} {x y z : View}

theorem AtAdmin.matched (h : AtAdmin c 0x123fe90 x z) (mt : Direct.Matches z y) :
    AtAdmin c 0x123fe90 {x with ram := y.ram} y := by
  let t := {z with ram := memStore (prepared c 0x123fe90 y.ram) (0x123fe90-72) (returnPc c)}
  have put : AtAdmin c 0x123fe90 {x with ram := y.ram} t :=
    ⟨h.pc,h.sp,h.cmd,h.reply,h.timeout,h.spins,h.keep,rfl⟩
  refine ⟨mt.pc.trans h.pc,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mt.regs]; exact h.sp
  · rw [mt.regs]; exact h.cmd
  · rw [mt.regs]; exact h.reply
  · rw [mt.regs]; exact h.timeout
  · rw [mt.regs]; exact h.spins
  · rw [mt.regs]; exact h.keep
  change y.ram = t.ram
  apply Std.ExtHashMap.ext_getElem?
  intro p
  change peek y.ram p = peek t.ram p
  have byte (a : Nat) (lo : a ≤ p.toNat) :
      p = BitVec.ofNat 64 a + BitVec.ofNat 64 (p.toNat-a) := by
    rw [← BitVec.ofNat_add,Nat.add_sub_cancel' lo]
    simp
  by_cases cmd : 0x123fe90 ≤ p.toNat ∧ p.toNat < 0x123fed0
  · refine (mt.mem p (.inl (.inr (.inl ⟨by omega,by omega⟩)))).trans ?_
    rw [byte _ cmd.1]
    have hi : p.toNat - 0x123fe90 < 64 := by omega
    exact (h.command _ hi).trans (put.command _ hi).symm
  by_cases slot : 0x123fe48 ≤ p.toNat ∧ p.toNat < 0x123fe50
  · refine (mt.mem p (.inl (.inr (.inl ⟨by omega,by omega⟩)))).trans ?_
    rw [byte _ slot.1,h.push,put.push]
    have hi : p.toNat - 0x123fe48 < 64 / 8 := by omega
    exact (WordAt.write (prepared c 0x123fe90 x.ram) 0x123fe48 (returnPc c) _ hi).trans
      (WordAt.write (prepared c 0x123fe90 y.ram) 0x123fe48 (returnPc c) _ hi).symm
  have away : Apart (fun q => q = p) 0x123fe90 64 := by
    refine ⟨by decide,?_⟩
    intro q eq
    rw [eq]
    change p.toNat < 0x123fe90 ∨ 0x123fed0 ≤ p.toNat
    omega
  have safe : Apart (fun q => q = p) (0x123fe90-72) 8 := by
    refine ⟨by decide,?_⟩
    intro q eq
    rw [eq]
    change p.toNat < 0x123fe48 ∨ 0x123fe50 ≤ p.toNat
    omega
  exact (put.frame away safe p rfl).symm

end Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
