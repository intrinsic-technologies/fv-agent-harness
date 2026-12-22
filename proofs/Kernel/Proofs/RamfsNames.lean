import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsSites
import Kernel.Proofs.FillCycle

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192

structure NameLoop (x : View) (start exit dst : Addr) (f : Nat → UInt8) (n i : Nat) (y : View) : Prop where
  pc : y.pc = if i = n then exit else start
  idx : y.regs[0] = bump i
  keep : KeepsRegs [0,1] x.regs y.regs
  copied : Bytes y.ram dst.toNat i f
  frame : Frame (fun p => ¬ Window dst.toNat n p) x.ram y.ram

theorem NameLoop.source (src i : Nat) :
    bump i + BitVec.ofNat 64 src = bump (src+i) := by
  rw [BitVec.add_comm]
  exact bump_add src i

theorem NameLoop.read {src n i : Nat} (lo : 0x20c000 ≤ src) (hi : src+n ≤ 0x20c3c0)
    (lt : i < n) : Inside fixedRO (bump (src+i)) 1 := by
  unfold Inside bump fixedRO inRO Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset
  rw [addr_nat (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem NameLoop.advance {x y z : View} {start exit dst : Addr}
    (rom : Addr → UInt8) (src : Nat) {n i : Nat}
    (safe : Inside Workspace dst n) (lt : i < n)
    (h : NameLoop x start exit dst (fun j => rom (bump (src+j))) n i y)
    (pc : z.pc = if condHolds 5 (cmpSpec (bump (i+1)) (bump n)) then start else exit)
    (regs : z.regs =
      Vector.set (Vector.set y.regs 1 ((rom (bump (src+i))).toBitVec.setWidth 64)) 0 (bump (i+1)))
    (ram : z.ram = memStore y.ram (dst+bump i) (rom (bump (src+i))).toBitVec) :
    NameLoop x start exit dst (fun j => rom (bump (src+j))) n (i+1) z := by
  have bound := safe.1
  refine ⟨pc.trans (bump_branch _ lt (by omega) _ _),by simp [regs],h.keep.trans ?_,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega) [regs]
  · rw [ram]
    exact Fill.extend (a := dst) (f := fun j => rom (bump (src+j))) (by omega) h.copied
  · rw [ram]
    have addr : (dst+bump i).toNat = dst.toNat+i := addr_sum _ i (by omega)
    exact Frame.afterWrite _ _ _ h.frame (by omega)
      fun _ outside lo hi => outside (by unfold Window; omega)

theorem NameLoop.run {x : View} (start exit dst : Addr) (f : Nat → UInt8) (n : Nat) (pos : 0 < n)
    (pc : x.pc = start) (index : x.regs[0] = 0)
    (body : ∀ {i y}, i < n → NameLoop x start exit dst f n i y →
      GuardCert 5 y (NameLoop x start exit dst f n (i+1))) :
    GuardCert (5*n) x (fun y => y.pc = exit ∧ y.regs[0] = bump n ∧ KeepsRegs [0,1] x.regs y.regs ∧
      Bytes y.ram dst.toNat n f ∧
      Frame (fun p => ¬ Window dst.toNat n p) x.ram y.ram) := by
  have init : NameLoop x start exit dst f n 0 x :=
    ⟨pc.trans (ite_eq_right (Nat.ne_of_lt pos)).symm,index,.refl _ _,fun _ lt => by omega,.refl _⟩
  apply (GuardCert.iterate (NameLoop x start exit dst f n) body n (Nat.zero_add n) init).weaken
  intro y h
  exact ⟨h.pc.trans (ite_eq_left rfl),h.idx,h.keep,h.copied,h.frame⟩

theorem secretName {x : View} (pc : x.pc = 0x2038c0) (index : x.regs[0] = 0)
    (dest : x.regs[15] = 0x224b70) :
    GuardCert (5*6) x (fun y => y.pc = 0x2038d4 ∧ y.regs[0] = bump 6 ∧
      KeepsRegs [0,1] x.regs y.regs ∧
      Bytes y.ram 0x224b70 6 (fun i => fixedAt (bump (0x20c020+i))) ∧
      Frame (fun p => ¬ Window 0x224b70 6 p) x.ram y.ram) := by
  refine NameLoop.run 0x2038c0 0x2038d4 0x224b70
    (fun i => fixedAt (bump (0x20c020+i))) 6 (by decide) pc index ?_
  intro i y lt h
  have ip : y.pc = 0x2038c0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have base : y.regs[15] = 0x224b70#64 := (h.keep 15 (by decide) (by decide)).trans dest
  have safe : Inside Workspace 0x224b70 6 := by direct_guard []
  have write : Inside Workspace (0x224b70#64 + bump i) 1 := safe.sub i 1 lt
  have rd := NameLoop.read (src := 0x20c020) (by decide) (by decide) lt
  apply GuardCert.atPc ip
  journal_rf_secret_name [h.idx,base,bump_next,NameLoop.source 0x20c020 i]
  apply GuardCert.done
  exact NameLoop.advance fixedAt 0x20c020 safe lt h rfl rfl rfl

theorem keyName {x : View} (pc : x.pc = 0x203990) (index : x.regs[0] = 0)
    (dest : x.regs[12] = 0x226bd8) :
    GuardCert (5*9) x (fun y => y.pc = 0x2039a4 ∧ y.regs[0] = bump 9 ∧
      KeepsRegs [0,1] x.regs y.regs ∧
      Bytes y.ram 0x226bd8 9 (fun i => fixedAt (bump (0x20c000+i))) ∧
      Frame (fun p => ¬ Window 0x226bd8 9 p) x.ram y.ram) := by
  refine NameLoop.run 0x203990 0x2039a4 0x226bd8
    (fun i => fixedAt (bump (0x20c000+i))) 9 (by decide) pc index ?_
  intro i y lt h
  have ip : y.pc = 0x203990 := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have base : y.regs[12] = 0x226bd8#64 := (h.keep 12 (by decide) (by decide)).trans dest
  have safe : Inside Workspace 0x226bd8 9 := by direct_guard []
  have write : Inside Workspace (0x226bd8#64 + bump i) 1 := safe.sub i 1 lt
  have rd := NameLoop.read (src := 0x20c000) (by decide) (by decide) lt
  apply GuardCert.atPc ip
  journal_rf_key_name [h.idx,base,bump_next,NameLoop.source 0x20c000 i]
  apply GuardCert.done
  exact NameLoop.advance fixedAt 0x20c000 safe lt h rfl rfl rfl

theorem workName {x : View} (pc : x.pc = 0x203a80) (index : x.regs[0] = 0)
    (dest : x.regs[12] = 0x228c40) :
    GuardCert (5*4) x (fun y => y.pc = 0x203a94 ∧ y.regs[0] = bump 4 ∧
      KeepsRegs [0,1] x.regs y.regs ∧
      Bytes y.ram 0x228c40 4 (fun i => fixedAt (bump (0x20c02d+i))) ∧
      Frame (fun p => ¬ Window 0x228c40 4 p) x.ram y.ram) := by
  refine NameLoop.run 0x203a80 0x203a94 0x228c40
    (fun i => fixedAt (bump (0x20c02d+i))) 4 (by decide) pc index ?_
  intro i y lt h
  have ip : y.pc = 0x203a80 := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have base : y.regs[12] = 0x228c40#64 := (h.keep 12 (by decide) (by decide)).trans dest
  have safe : Inside Workspace 0x228c40 4 := by direct_guard []
  have write : Inside Workspace (0x228c40#64 + bump i) 1 := safe.sub i 1 lt
  have rd := NameLoop.read (src := 0x20c02d) (by decide) (by decide) lt
  apply GuardCert.atPc ip
  journal_rf_work_name [h.idx,base,bump_next,NameLoop.source 0x20c02d i]
  apply GuardCert.done
  exact NameLoop.advance fixedAt 0x20c02d safe lt h rfl rfl rfl

end Kernel.Proofs.Direct.Ramfs
