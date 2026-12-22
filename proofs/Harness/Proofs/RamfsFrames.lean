import Harness.Proofs.RamfsSteps

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

structure Entry (r : KernelRun) (k : Nat) (root pc sp ret : Word) : Prop where
  reach : Reached r k root pc
  ptr : reg (stage r k) 4 = sp
  val : memLoad (r.state k).cpu.external sp 64 = ret
  low : ret.toNat < 2^32

def frameInit (r : KernelRun) (k : Nat) (sp ret : Word) (m : Ram) := Spills m sp [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 13, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret]

theorem initStart (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x2037f0 sp ret) (map : Direct.Mapped r k root)
    (P : Word → Prop) :
    ∃ l v, Path r k l root sp P v ∧ v.pc = 0x203801 ∧ v.g 4 = down sp 72 ∧
      v.g 5 = down sp 8 ∧ frameInit r k sp ret v.ram ∧
      sameArea (r.state k).cpu.external v.ram 0x20d000 0x629980 ∧
      v.g 7 = reg (stage r k) 7 ∧ v.g 6 = reg (stage r k) 6 ∧
      v.g 2 = reg (stage r k) 2 ∧ v.g 1 = reg (stage r k) 1 := by
  have s := beginSegment (arena sp P) entry.reach map
  have s := s.castReg 4 (down sp 0) (entry.ptr.trans (down_zero sp).symm)
  have saved : Spills (r.state k).cpu.external sp [ret] := by
    rw [Spills]; exact ⟨by change memLoad _ (down sp 0) 64 = _; rw [down_zero]; exact entry.val,trivial⟩
  have same := sameArea.refl (r.state k).cpu.external 0x20d000 0x629980
  have here := s.room room
  have s := s.next o i2037f0 rfl ((s.room room).push 0 (by decide) rfl)
  have s := s.castReg 4 (down sp 8) (down_sub sp 0 8)
  have s := s.castRam (memStore _ (down sp 8) (reg (stage r k) 5)) (by
    change memStore _ (down sp 0 - 8) (reg (stage r k) 5) = _
    rw [show down sp 0 - 8 = down sp 8 from down_sub sp 0 8])
  have bd0 := room.cell 8 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 5) bd0.hi (.inr (Nat.le_trans (by decide) bd0.lo)))
  have saved := saved.push here (reg (stage r k) 5) (by simp)
  have s := s.next o i2037f1 rfl trivial
  have here := s.room room
  have s := s.next o i2037f4 rfl ((s.room room).push 8 (by decide) rfl)
  have s := s.castReg 4 (down sp 16) (down_sub sp 8 8)
  have s := s.castRam (memStore _ (down sp 16) (reg (stage r k) 15)) (by
    change memStore _ (down sp 8 - 8) (reg (stage r k) 15) = _
    rw [show down sp 8 - 8 = down sp 16 from down_sub sp 8 8])
  have bd8 := room.cell 16 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 15) bd8.hi (.inr (Nat.le_trans (by decide) bd8.lo)))
  have saved := saved.push here (reg (stage r k) 15) (by simp)
  have here := s.room room
  have s := s.next o i2037f6 rfl ((s.room room).push 16 (by decide) rfl)
  have s := s.castReg 4 (down sp 24) (down_sub sp 16 8)
  have s := s.castRam (memStore _ (down sp 24) (reg (stage r k) 14)) (by
    change memStore _ (down sp 16 - 8) (reg (stage r k) 14) = _
    rw [show down sp 16 - 8 = down sp 24 from down_sub sp 16 8])
  have bd16 := room.cell 24 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 14) bd16.hi (.inr (Nat.le_trans (by decide) bd16.lo)))
  have saved := saved.push here (reg (stage r k) 14) (by simp)
  have here := s.room room
  have s := s.next o i2037f8 rfl ((s.room room).push 24 (by decide) rfl)
  have s := s.castReg 4 (down sp 32) (down_sub sp 24 8)
  have s := s.castRam (memStore _ (down sp 32) (reg (stage r k) 13)) (by
    change memStore _ (down sp 24 - 8) (reg (stage r k) 13) = _
    rw [show down sp 24 - 8 = down sp 32 from down_sub sp 24 8])
  have bd24 := room.cell 32 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 13) bd24.hi (.inr (Nat.le_trans (by decide) bd24.lo)))
  have saved := saved.push here (reg (stage r k) 13) (by simp)
  have here := s.room room
  have s := s.next o i2037fa rfl ((s.room room).push 32 (by decide) rfl)
  have s := s.castReg 4 (down sp 40) (down_sub sp 32 8)
  have s := s.castRam (memStore _ (down sp 40) (reg (stage r k) 12)) (by
    change memStore _ (down sp 32 - 8) (reg (stage r k) 12) = _
    rw [show down sp 32 - 8 = down sp 40 from down_sub sp 32 8])
  have bd32 := room.cell 40 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 12) bd32.hi (.inr (Nat.le_trans (by decide) bd32.lo)))
  have saved := saved.push here (reg (stage r k) 12) (by simp)
  have here := s.room room
  have s := s.next o i2037fc rfl ((s.room room).push 40 (by decide) rfl)
  have s := s.castReg 4 (down sp 48) (down_sub sp 40 8)
  have s := s.castRam (memStore _ (down sp 48) (reg (stage r k) 3)) (by
    change memStore _ (down sp 40 - 8) (reg (stage r k) 3) = _
    rw [show down sp 40 - 8 = down sp 48 from down_sub sp 40 8])
  have bd40 := room.cell 48 (by decide)
  have same := same.trans (sameArea.store (z := reg (stage r k) 3) bd40.hi (.inr (Nat.le_trans (by decide) bd40.lo)))
  have saved := saved.push here (reg (stage r k) 3) (by simp)
  have s := s.next o i2037fd rfl trivial
  have s := s.castReg 4 (down sp 72) (down_sub sp 48 24)
  exact ⟨_,_,s,rfl,rfl,rfl,saved,same,rfl,rfl,rfl,rfl⟩

theorem initFinish (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Path r k l root sp P v)
    (pc : v.pc = 0x203b41) (ptr : v.g 4 = down sp 72) (saved : frameInit r k sp ret v.ram)
    (_other : ∀ j, callee j → j ≠ 4 → j ∉ ([5, 15, 14, 13, 12, 3] : List Gpr) → v.g j = reg (stage r k) j) :
    ∃ u, SyscallResult r k u root ret sp (v.g 0) (arena sp P) ∧
      ∀ x : Word, x.toNat < 0x1600000 → (r.state u).cpu.external[x]? = v.ram[x]? := by
  unfold frameInit at saved
  simp only [Spills,List.length_cons,List.length_nil] at saved
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.next o i203b41 pc trivial
  have s := s.castReg 4 (down sp 48) (down_add sp 48 24)
  have s := s.next o i203b45 rfl ((s.room room).cell 48 (by decide))
  have s := s.castReg 4 (down sp 40) (down_add sp 40 8)
  have s := s.castReg 3 (reg (stage r k) 3) saved.1
  have s := s.next o i203b46 rfl ((s.room room).cell 40 (by decide))
  have s := s.castReg 4 (down sp 32) (down_add sp 32 8)
  have s := s.castReg 12 (reg (stage r k) 12) saved.2.1
  have s := s.next o i203b48 rfl ((s.room room).cell 32 (by decide))
  have s := s.castReg 4 (down sp 24) (down_add sp 24 8)
  have s := s.castReg 13 (reg (stage r k) 13) saved.2.2.1
  have s := s.next o i203b4a rfl ((s.room room).cell 24 (by decide))
  have s := s.castReg 4 (down sp 16) (down_add sp 16 8)
  have s := s.castReg 14 (reg (stage r k) 14) saved.2.2.2.1
  have s := s.next o i203b4c rfl ((s.room room).cell 16 (by decide))
  have s := s.castReg 4 (down sp 8) (down_add sp 8 8)
  have s := s.castReg 15 (reg (stage r k) 15) saved.2.2.2.2.1
  have s := s.next o i203b4e rfl ((s.room room).cell 8 (by decide))
  have s := s.castReg 4 (down sp 0) (down_add sp 0 8)
  have s := s.castReg 5 (reg (stage r k) 5) saved.2.2.2.2.2.1
  have rt : memLoad v.ram sp 64 = ret := by
    rw [←down_zero sp]; exact saved.2.2.2.2.2.2.1
  have s := s.castReg 4 sp (down_zero sp)
  have s := s.next o i203b4f rfl (by exact ⟨s.cell (by rw [←down_zero sp]; exact room.cell 0 (by decide)),by change (memLoad v.ram sp 64).toNat < _; rw [rt]; exact low⟩)
  refine ⟨_,⟨s.dest rt,s.model.regs 4,s.model.regs 0,?_,s.flow⟩,fun x hx => s.model.mem x (.inl hx)⟩
  intro j cal ne
  rw [s.model.regs]
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction | exact _other _ (by unfold callee; decide) (by decide) (by decide)

def frameOpen (r : KernelRun) (k : Nat) (sp ret : Word) (m : Ram) := Spills m sp [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 13, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret]

theorem openFinish (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Path r k l root sp P v)
    (pc : v.pc = 0x203efe) (ptr : v.g 4 = down sp 72) (saved : frameOpen r k sp ret v.ram)
    (_other : ∀ j, callee j → j ≠ 4 → j ∉ ([5, 15, 14, 13, 12, 3] : List Gpr) → v.g j = reg (stage r k) j) :
    ∃ u, SyscallResult r k u root ret sp (v.g 0) (arena sp P) ∧
      ∀ x : Word, x.toNat < 0x1600000 → (r.state u).cpu.external[x]? = v.ram[x]? := by
  unfold frameOpen at saved
  simp only [Spills,List.length_cons,List.length_nil] at saved
  have s := s.castReg 4 (down sp 72) ptr
  have s := s.next o i203efe pc trivial
  have s := s.castReg 4 (down sp 48) (down_add sp 48 24)
  have s := s.next o i203f02 rfl ((s.room room).cell 48 (by decide))
  have s := s.castReg 4 (down sp 40) (down_add sp 40 8)
  have s := s.castReg 3 (reg (stage r k) 3) saved.1
  have s := s.next o i203f03 rfl ((s.room room).cell 40 (by decide))
  have s := s.castReg 4 (down sp 32) (down_add sp 32 8)
  have s := s.castReg 12 (reg (stage r k) 12) saved.2.1
  have s := s.next o i203f05 rfl ((s.room room).cell 32 (by decide))
  have s := s.castReg 4 (down sp 24) (down_add sp 24 8)
  have s := s.castReg 13 (reg (stage r k) 13) saved.2.2.1
  have s := s.next o i203f07 rfl ((s.room room).cell 24 (by decide))
  have s := s.castReg 4 (down sp 16) (down_add sp 16 8)
  have s := s.castReg 14 (reg (stage r k) 14) saved.2.2.2.1
  have s := s.next o i203f09 rfl ((s.room room).cell 16 (by decide))
  have s := s.castReg 4 (down sp 8) (down_add sp 8 8)
  have s := s.castReg 15 (reg (stage r k) 15) saved.2.2.2.2.1
  have s := s.next o i203f0b rfl ((s.room room).cell 8 (by decide))
  have s := s.castReg 4 (down sp 0) (down_add sp 0 8)
  have s := s.castReg 5 (reg (stage r k) 5) saved.2.2.2.2.2.1
  have rt : memLoad v.ram sp 64 = ret := by
    rw [←down_zero sp]; exact saved.2.2.2.2.2.2.1
  have s := s.castReg 4 sp (down_zero sp)
  have s := s.next o i203f0c rfl (by exact ⟨s.cell (by rw [←down_zero sp]; exact room.cell 0 (by decide)),by change (memLoad v.ram sp 64).toNat < _; rw [rt]; exact low⟩)
  refine ⟨_,⟨s.dest rt,s.model.regs 4,s.model.regs 0,?_,s.flow⟩,fun x hx => s.model.mem x (.inl hx)⟩
  intro j cal ne
  rw [s.model.regs]
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction | exact _other _ (by unfold callee; decide) (by decide) (by decide)

def frameRmdir (r : KernelRun) (k : Nat) (sp ret : Word) (m : Ram) := Spills m sp [reg (stage r k) 3, reg (stage r k) 5, ret]

theorem rmdirFinish (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Path r k l root sp P v)
    (pc : v.pc = 0x2047ef) (ptr : v.g 4 = down sp 24) (saved : frameRmdir r k sp ret v.ram)
    (_other : ∀ j, callee j → j ≠ 4 → j ∉ ([5, 3] : List Gpr) → v.g j = reg (stage r k) j) :
    ∃ u, SyscallResult r k u root ret sp (v.g 0) (arena sp P) ∧
      ∀ x : Word, x.toNat < 0x1600000 → (r.state u).cpu.external[x]? = v.ram[x]? := by
  unfold frameRmdir at saved
  simp only [Spills,List.length_cons,List.length_nil] at saved
  have s := s.castReg 4 (down sp 24) ptr
  have s := s.next o i2047ef pc trivial
  have s := s.castReg 4 (down sp 16) (down_add sp 16 8)
  have s := s.next o i2047f3 rfl ((s.room room).cell 16 (by decide))
  have s := s.castReg 4 (down sp 8) (down_add sp 8 8)
  have s := s.castReg 3 (reg (stage r k) 3) saved.1
  have s := s.next o i2047f4 rfl ((s.room room).cell 8 (by decide))
  have s := s.castReg 4 (down sp 0) (down_add sp 0 8)
  have s := s.castReg 5 (reg (stage r k) 5) saved.2.1
  have rt : memLoad v.ram sp 64 = ret := by
    rw [←down_zero sp]; exact saved.2.2.1
  have s := s.castReg 4 sp (down_zero sp)
  have s := s.next o i2047f5 rfl (by exact ⟨s.cell (by rw [←down_zero sp]; exact room.cell 0 (by decide)),by change (memLoad v.ram sp 64).toNat < _; rw [rt]; exact low⟩)
  refine ⟨_,⟨s.dest rt,s.model.regs 4,s.model.regs 0,?_,s.flow⟩,fun x hx => s.model.mem x (.inl hx)⟩
  intro j cal ne
  rw [s.model.regs]
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction | exact _other _ (by unfold callee; decide) (by decide) (by decide)

def frameUnlink (r : KernelRun) (k : Nat) (sp ret : Word) (m : Ram) := Spills m sp [reg (stage r k) 3, reg (stage r k) 5, ret]

theorem unlinkFinish (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Path r k l root sp P v)
    (pc : v.pc = 0x20498f) (ptr : v.g 4 = down sp 24) (saved : frameUnlink r k sp ret v.ram)
    (_other : ∀ j, callee j → j ≠ 4 → j ∉ ([5, 3] : List Gpr) → v.g j = reg (stage r k) j) :
    ∃ u, SyscallResult r k u root ret sp (v.g 0) (arena sp P) ∧
      ∀ x : Word, x.toNat < 0x1600000 → (r.state u).cpu.external[x]? = v.ram[x]? := by
  unfold frameUnlink at saved
  simp only [Spills,List.length_cons,List.length_nil] at saved
  have s := s.castReg 4 (down sp 24) ptr
  have s := s.next o i20498f pc trivial
  have s := s.castReg 4 (down sp 16) (down_add sp 16 8)
  have s := s.next o i204993 rfl ((s.room room).cell 16 (by decide))
  have s := s.castReg 4 (down sp 8) (down_add sp 8 8)
  have s := s.castReg 3 (reg (stage r k) 3) saved.1
  have s := s.next o i204994 rfl ((s.room room).cell 8 (by decide))
  have s := s.castReg 4 (down sp 0) (down_add sp 0 8)
  have s := s.castReg 5 (reg (stage r k) 5) saved.2.1
  have rt : memLoad v.ram sp 64 = ret := by
    rw [←down_zero sp]; exact saved.2.2.1
  have s := s.castReg 4 sp (down_zero sp)
  have s := s.next o i204995 rfl (by exact ⟨s.cell (by rw [←down_zero sp]; exact room.cell 0 (by decide)),by change (memLoad v.ram sp 64).toNat < _; rw [rt]; exact low⟩)
  refine ⟨_,⟨s.dest rt,s.model.regs 4,s.model.regs 0,?_,s.flow⟩,fun x hx => s.model.mem x (.inl hx)⟩
  intro j cal ne
  rw [s.model.regs]
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction | exact _other _ (by unfold callee; decide) (by decide) (by decide)

def frameRename (r : KernelRun) (k : Nat) (sp ret : Word) (m : Ram) := Spills m sp [reg (stage r k) 3, reg (stage r k) 12, reg (stage r k) 14, reg (stage r k) 15, reg (stage r k) 5, ret]

theorem renameFinish (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Path r k l root sp P v)
    (pc : v.pc = 0x204b0e) (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (_other : ∀ j, callee j → j ≠ 4 → j ∉ ([5, 15, 14, 12, 3] : List Gpr) → v.g j = reg (stage r k) j) :
    ∃ u, SyscallResult r k u root ret sp (v.g 0) (arena sp P) ∧
      ∀ x : Word, x.toNat < 0x1600000 → (r.state u).cpu.external[x]? = v.ram[x]? := by
  unfold frameRename at saved
  simp only [Spills,List.length_cons,List.length_nil] at saved
  have s := s.castReg 4 (down sp 56) ptr
  have s := s.next o i204b0e pc trivial
  have s := s.castReg 4 (down sp 40) (down_add sp 40 16)
  have s := s.next o i204b12 rfl ((s.room room).cell 40 (by decide))
  have s := s.castReg 4 (down sp 32) (down_add sp 32 8)
  have s := s.castReg 3 (reg (stage r k) 3) saved.1
  have s := s.next o i204b13 rfl ((s.room room).cell 32 (by decide))
  have s := s.castReg 4 (down sp 24) (down_add sp 24 8)
  have s := s.castReg 12 (reg (stage r k) 12) saved.2.1
  have s := s.next o i204b15 rfl ((s.room room).cell 24 (by decide))
  have s := s.castReg 4 (down sp 16) (down_add sp 16 8)
  have s := s.castReg 14 (reg (stage r k) 14) saved.2.2.1
  have s := s.next o i204b17 rfl ((s.room room).cell 16 (by decide))
  have s := s.castReg 4 (down sp 8) (down_add sp 8 8)
  have s := s.castReg 15 (reg (stage r k) 15) saved.2.2.2.1
  have s := s.next o i204b19 rfl ((s.room room).cell 8 (by decide))
  have s := s.castReg 4 (down sp 0) (down_add sp 0 8)
  have s := s.castReg 5 (reg (stage r k) 5) saved.2.2.2.2.1
  have rt : memLoad v.ram sp 64 = ret := by
    rw [←down_zero sp]; exact saved.2.2.2.2.2.1
  have s := s.castReg 4 sp (down_zero sp)
  have s := s.next o i204b1a rfl (by exact ⟨s.cell (by rw [←down_zero sp]; exact room.cell 0 (by decide)),by change (memLoad v.ram sp 64).toNat < _; rw [rt]; exact low⟩)
  refine ⟨_,⟨s.dest rt,s.model.regs 4,s.model.regs 0,?_,s.flow⟩,fun x hx => s.model.mem x (.inl hx)⟩
  intro j cal ne
  rw [s.model.regs]
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction | exact _other _ (by unfold callee; decide) (by decide) (by decide)

def frameChdir (r : KernelRun) (k : Nat) (sp ret : Word) (m : Ram) := Spills m sp [reg (stage r k) 3, reg (stage r k) 5, ret]

theorem chdirFinish (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Path r k l root sp P v)
    (pc : v.pc = 0x204d4f) (ptr : v.g 4 = down sp 24) (saved : frameChdir r k sp ret v.ram)
    (_other : ∀ j, callee j → j ≠ 4 → j ∉ ([5, 3] : List Gpr) → v.g j = reg (stage r k) j) :
    ∃ u, SyscallResult r k u root ret sp (v.g 0) (arena sp P) ∧
      ∀ x : Word, x.toNat < 0x1600000 → (r.state u).cpu.external[x]? = v.ram[x]? := by
  unfold frameChdir at saved
  simp only [Spills,List.length_cons,List.length_nil] at saved
  have s := s.castReg 4 (down sp 24) ptr
  have s := s.next o i204d4f pc trivial
  have s := s.castReg 4 (down sp 16) (down_add sp 16 8)
  have s := s.next o i204d53 rfl ((s.room room).cell 16 (by decide))
  have s := s.castReg 4 (down sp 8) (down_add sp 8 8)
  have s := s.castReg 3 (reg (stage r k) 3) saved.1
  have s := s.next o i204d54 rfl ((s.room room).cell 8 (by decide))
  have s := s.castReg 4 (down sp 0) (down_add sp 0 8)
  have s := s.castReg 5 (reg (stage r k) 5) saved.2.1
  have rt : memLoad v.ram sp 64 = ret := by
    rw [←down_zero sp]; exact saved.2.2.1
  have s := s.castReg 4 sp (down_zero sp)
  have s := s.next o i204d55 rfl (by exact ⟨s.cell (by rw [←down_zero sp]; exact room.cell 0 (by decide)),by change (memLoad v.ram sp 64).toNat < _; rw [rt]; exact low⟩)
  refine ⟨_,⟨s.dest rt,s.model.regs 4,s.model.regs 0,?_,s.flow⟩,fun x hx => s.model.mem x (.inl hx)⟩
  intro j cal ne
  rw [s.model.regs]
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | contradiction | exact _other _ (by unfold callee; decide) (by decide) (by decide)

end RamfsMut
end JobChannel.HTTPS.Agent.Low
