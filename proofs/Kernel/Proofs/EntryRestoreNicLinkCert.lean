import Kernel.Proofs.EntryRestoreNicLink

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Link
open X86 X86.Machine X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def cost (g mask : Addr) : Nat :=
  (if 4 < g.toNat then 0 else
    (if enabled mask g then
      (if g = 1 then 0 else
        (if g = 0 then 1 else 0) + 2) + 2
      else 0) + 4) + 2

structure Exit (reject payload other : Addr) (x y : View) : Prop where
  ram : y.ram = x.ram
  keep : KeepsRegs [6,7,8] x.regs y.regs
  si : y.regs[6] = 0
  dx : y.regs[2] = 1
  group : y.regs[9] = x.regs[9]
  route :
    (y.pc = reject ∧ y.regs[7] = x.regs[7]) ∨
    (y.regs[9].toNat < 5 ∧ y.regs[9] ≠ 1 ∧
      ((y.pc = payload ∧ y.regs[9] = 0 ∧ y.regs[7].toNat = 64*x.regs[7].toNat) ∨
       (y.pc = other ∧ y.regs[9] ≠ 0 ∧ y.regs[7] = x.regs[7])))

variable {p reject payload other : Addr} {x : View}

theorem copied_keep (r : Regs) : KeepsRegs [6,7,8] r (copied r) := by
  intro j hj free
  have s : 6 ≠ j := fun e => free (by simp [e])
  have g : 8 ≠ j := fun e => free (by simp [e])
  simp [copied,s,g]

theorem shifted_keep (r : Regs) :
    KeepsRegs [6,7,8] r (Vector.set (copied r) 7 (scaled r[7])) := by
  apply (copied_keep r).trans
  intro j hj free
  have diff : 7 ≠ j := fun e => free (by simp [e])
  simp [diff]

theorem Exit.rejected (dx : x.regs[2] = 1) (f : Addr) :
    Exit reject payload other x ⟨reject,copied x.regs,f,x.ram⟩ := by
  exact ⟨rfl,copied_keep _,by simp [copied],by simp [copied,dx],by simp [copied],
    .inl ⟨rfl,by simp [copied]⟩⟩

theorem Exit.nonlink (dx : x.regs[2] = 1) (small : x.regs[9].toNat < 5)
    (ne : x.regs[9] ≠ 1) (nz : x.regs[9] ≠ 0) (f : Addr) :
    Exit reject payload other x ⟨other,copied x.regs,f,x.ram⟩ := by
  refine ⟨rfl,copied_keep _,by simp [copied],by simp [copied,dx],by simp [copied],.inr ?_⟩
  refine ⟨?_,?_,.inr ⟨rfl,?_,?_⟩⟩
  · simpa [copied] using small
  · simpa [copied] using ne
  · simpa [copied] using nz
  · simp [copied]

theorem Exit.link (dx : x.regs[2] = 1) (idx : x.regs[7].toNat < 16)
    (z : x.regs[9] = 0) (f : Addr) :
    Exit reject payload other x
      ⟨payload,Vector.set (copied x.regs) 7 (scaled x.regs[7]),f,x.ram⟩ := by
  refine ⟨rfl,shifted_keep _,by simp [copied],by simp [copied,dx],by simp [copied],.inr ?_⟩
  refine ⟨?_,?_,.inl ⟨rfl,?_,?_⟩⟩
  · simp [copied,z]
  · simp [copied,z]
  · simp [copied,z]
  · simp [scaled_nat _ idx]

theorem Sites.cert (h : Sites p reject payload other) (pc : x.pc = p)
    (group : x.regs[9].toNat < 65536) (idx : x.regs[7].toNat < 16)
    (si : x.regs[6] = 0) (dx : x.regs[2] = 1) :
    Cert (cost x.regs[9] x.regs[13]) x (Exit reject payload other x) := by
  apply Cert.atPc pc
  unfold cost
  refine h.range group fun f => ?_
  by_cases above : 4 < x.regs[9].toNat
  · rw [ite_eq_left above,ite_eq_left above]
    exact .done ⟨rfl,KeepsRegs.refl _ _,si,dx,rfl,.inl ⟨rfl,rfl⟩⟩
  rw [ite_eq_right above,ite_eq_right above]
  have small : x.regs[9].toNat < 5 := by omega
  refine h.mask small fun k => ?_
  by_cases bit : enabled x.regs[13] x.regs[9] = true
  · rw [ite_eq_left bit,ite_eq_left bit]
    refine h.one (r := x.regs) small fun j => ?_
    by_cases one : x.regs[9] = 1
    · rw [ite_eq_left one,ite_eq_left one]
      exact .done (Exit.rejected dx j)
    rw [ite_eq_right one,ite_eq_right one]
    refine h.zero (r := x.regs) small fun i => ?_
    by_cases zero : x.regs[9] = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact h.shift (r := x.regs) (Exit.link dx idx zero)
    rw [ite_eq_right zero,ite_eq_right zero]
    exact .done (Exit.nonlink dx small one zero i)
  rw [ite_eq_right bit,ite_eq_right bit]
  exact .done (Exit.rejected dx k)

end Kernel.Proofs.Direct.EntryRestore.Nic.Link
