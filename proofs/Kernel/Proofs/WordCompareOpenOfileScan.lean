import Kernel.Proofs.WordCompareOpenOfileSites
import Kernel.Proofs.KernelTables.RuntimeFdOpenFile
import Kernel.Proofs.FsRunProbe
import Kernel.Proofs.FsRecoveryInodeBlocks

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe ForkTables
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x : View} {j : Nat}

theorem area (hj : j < 128) : Inside Workspace (ofileAddr j) 24 := by
  have := ofileAddr_nat j hj
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

structure Read (x : View) (v : BitVec 32) (y : View) : Prop where
  pc : y.pc = if v = 0 then 0x202188 else 0x2021c0
  refs : y.regs[11] = v.setWidth 64
  keep : KeepsRegs [11] x.regs y.regs
  ram : y.ram = x.ram

theorem read (hj : j < 128) (pc : x.pc = 0x202180) (ptr : x.regs[9] = ofileAddr j) :
    Cert 3 x (Read x (memLoad x.ram (ofileAddr j) 32)) := by
  apply Cert.atPc pc
  slot_step ip202180 with [Direct.RandomRun.load32X,ptr]
  · have := ofileAddr_nat j hj
    exact ⟨by omega,by omega,fun _ _ _ => .inl (.inl ⟨by omega,by omega⟩)⟩
  slot_step ip202183 with [Direct.PrepMap.test32X,zext32_low]
  refine Cert.jcc ip202186 0x2021c0 0x202188 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨Direct.FsRun.Create.test32_branch _ _ _ _,?_,?_,rfl⟩
  · simp
  · intro k hk free
    have ne : 11 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem test {v : BitVec 32} (pc : x.pc = 0x2021c0) (refs : x.regs[11] = v.setWidth 64) :
    Cert 2 x (fun y => y.pc = (if v = 0 then 0x2021dc else 0x2021c5) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2021c0 with [Direct.PrepMap.test32X,refs,zext32_low]
  refine Cert.jcc ip2021c3 0x2021dc 0x2021c5 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  exact .done ⟨Direct.FsRecovery.Inode.branch32 _ _ _ _,rfl,rfl⟩

def head (j : Nat) : Addr := if j = 128 then 0x2021d5 else 0x202180

structure Next (x : View) (j : Nat) (y : View) : Prop where
  pc : y.pc = head j
  ptr : y.regs[9] = ofileAddr j
  idx : y.regs[10] = bump j
  keep : KeepsRegs [9,10,11] x.regs y.regs
  ram : y.ram = x.ram

theorem advance (hj : j < 128) (pc : x.pc = 0x2021c5)
    (ptr : x.regs[9] = ofileAddr j) (idx : x.regs[10] = bump j) :
    Cert 4 x (Next x (j+1)) := by
  apply Cert.atPc pc
  slot_step ip2021c5 with [idx,bump_next]
  slot_step ip2021c8 with [ptr,ofileAddr_next]
  slot_step ip2021cc with [bump_next]
  refine Cert.jcc ip2021d3 0x202180 0x2021d5 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨bump_branch (limit := 128) _ hj (by decide) _ _,?_,?_,?_,rfl⟩
  · simp; exact ofileAddr_next _
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

def scanCost (m : Ram) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if memLoad m (ofileAddr j) 32 = 0 then 3 else 3 + (2 + (4 + scanCost m (j+1) k))

def stop (r : Option Nat) (y : View) : Prop :=
  match r with
  | none => y.pc = 0x2021d5
  | some j => y.pc = 0x202188 ∧ j < 128 ∧ y.regs[9] = ofileAddr j ∧
      y.regs[10] = bump j ∧ y.regs[11] = 0 ∧ memLoad y.ram (ofileAddr j) 32 = 0

structure Found (x : View) (r : Option Nat) (y : View) : Prop where
  path : stop r y
  keep : KeepsRegs [9,10,11] x.regs y.regs
  ram : y.ram = x.ram

theorem scan (k : Nat) (count : j+k = 128) (pc : x.pc = head j)
    (ptr : x.regs[9] = ofileAddr j) (idx : x.regs[10] = bump j) :
    Cert (scanCost x.ram j k) x (Found x (firstUnused x.ram j k)) := by
  induction k generalizing j x with
  | zero =>
    have last : j = 128 := count
    exact .done ⟨pc.trans (ite_eq_left last),.refl _ _,rfl⟩
  | succ k ih =>
    have hj : j < 128 := by omega
    have load := read hj (pc.trans (ite_eq_right (Nat.ne_of_lt hj))) ptr
    rw [scanCost,firstUnused]
    by_cases free : memLoad x.ram (ofileAddr j) 32 = 0
    · rw [ite_eq_left free,ite_eq_left free]
      apply load.weaken
      intro y h
      refine ⟨⟨h.pc.trans (ite_eq_left free),hj,(h.keep 9 (by decide) (by decide)).trans ptr,
        (h.keep 10 (by decide) (by decide)).trans idx,?_,?_⟩,
        h.keep.mono (by simp),h.ram⟩
      · rw [h.refs,free]; rfl
      · rw [h.ram,free]
    · rw [ite_eq_right free,ite_eq_right free]
      apply load.bind
      intro y h
      apply (test (h.pc.trans (ite_eq_right free)) h.refs).bind
      rintro z ⟨ip,regs,ram⟩
      have p : z.regs[9] = ofileAddr j := by
        rw [regs]; exact (h.keep 9 (by decide) (by decide)).trans ptr
      have a : z.regs[10] = bump j := by
        rw [regs]; exact (h.keep 10 (by decide) (by decide)).trans idx
      apply (advance hj (ip.trans (ite_eq_right free)) p a).bind
      intro t u
      have rest := ih (x := t) (j := j+1) (by omega) u.pc u.ptr u.idx
      have eq := u.ram.trans (ram.trans h.ram)
      rw [eq] at rest
      apply rest.weaken
      intro w out
      have keep : KeepsRegs [9,10,11] x.regs z.regs := by
        rw [regs]; exact h.keep.mono (by simp)
      exact ⟨out.path,(keep.trans u.keep).trans out.keep,out.ram.trans eq⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
