import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsKeyCounter
import Kernel.Proofs.RamfsSecretNode
import Kernel.Proofs.RamfsSecretStart

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

def secretCost : Nat := 9 + (Fill.cost 0x2068 + (9 + (5*6 + 9)))

theorem secretCost_eq : secretCost = 33250 := by decide

structure Secret (x y : View) : Prop where
  pc : y.pc = 0x203920
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  dx : y.regs[2] = 1
  next : memLoad y.ram 0x4292e0 64 = 3
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  inode : SecretNode y.ram
  frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x224b48 0x2068 p ∧
    ¬ Window 0x4292e0 8 p) x.ram y.ram

variable {x y z t u : View}

structure SecretWritten (x y : View) : Prop where
  pc : y.pc = 0x2038c0
  index : y.regs[0] = 0
  keep : KeepsRegs [0] x.regs y.regs
  mem : y.ram = secretStores x.ram

theorem secretWrite (h : SecretCleared x y) : GuardCert 9 y (SecretWritten y) := by
  have cell : memLoad y.ram 0x4292e0#64 64 = 2#64 := h.num
  apply GuardCert.atPc h.pc
  journal_rf_secret_number [h.base,cell]
  journal_rf_secret_fields [h.offset]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Form.xor_self]
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [secretStores,h.offset]

structure SecretDone (x y : View) : Prop where
  pc : y.pc = 0x203920
  dx : y.regs[2] = 1
  keep : KeepsRegs [2,6] x.regs y.regs
  mem : y.ram = memStore x.ram 0x224b76 0#8

theorem secretCounter (pc : x.pc = 0x203912) (num : memLoad x.ram 0x4292e0 64 = 3) :
    GuardCert 2 x (fun y => y.pc = 0x203920 ∧ y.regs = x.regs ∧ y.ram = x.ram) :=
  counterNotEqual (dest := 0x2039d7) ip203912 ip20391a pc
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    (by direct_bounds) num (by decide +kernel)

theorem secretTerminate (pc : x.pc = 0x2038d4) (bx : x.regs[3] = 1)
    (unused : x.regs[12] = 0) (off : x.regs[13] = 0x2068) :
    GuardCert 7 x (fun y => y.pc = 0x203912 ∧ y.regs[2] = 1 ∧ KeepsRegs [2,6] x.regs y.regs ∧
      y.ram = memStore x.ram 0x224b76 0#8) := by
  have pos (af : Bool) : condHolds 8#4 (testSpec af 1#64 1#64) = false := rfl
  apply GuardCert.atPc pc
  journal_rf_secret_done [off,bx,unused]
  journal_reg_step ip203902 with [bx]
  journal_direct_jcc32 ip203905 to 0x203b50 else 0x20390b
  journal_reg_step ip20390b with [pos]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem secretDone (pc : x.pc = 0x2038d4) (bx : x.regs[3] = 1) (unused : x.regs[12] = 0)
    (off : x.regs[13] = 0x2068) (num : memLoad x.ram 0x4292e0 64 = 3) :
    GuardCert 9 x (SecretDone x) := by
  change GuardCert (7+2) x (SecretDone x)
  refine (secretTerminate pc bx unused off).bind fun y h => ?_
  obtain ⟨ip,dx,keep,ram⟩ := h
  have next : memLoad y.ram 0x4292e0 64 = 3 := by
    rw [ram,read_past _ _ _ _ _ (by decide)]
    exact num
  refine (secretCounter ip next).weaken fun _ b => ?_
  obtain ⟨exit,regs,mem⟩ := b
  exact ⟨exit,regs.symm ▸ dx,regs.symm ▸ keep,mem.trans ram⟩

theorem secretFinish (a : SecretCleared x y) (b : SecretWritten y z)
    (bp : x.regs[5] = 0x123ffd0) (keep : KeepsRegs [0,1] z.regs t.regs)
    (name : Bytes t.ram 0x224b70 6 (fun i => fixedAt (bump (0x20c020+i))))
    (copy : Frame (fun p => ¬ Window 0x224b70 6 p) z.ram t.ram)
    (c : SecretDone t u) : Secret x u := by
  have last : Frame (fun p => ¬ Window 0x224b76 1 p) t.ram u.ram := by
    rw [c.mem]
    exact away _ 0x224b76 0#8 (by decide) fun _ hp hi => hi hp
  have written : Frame (fun p => ¬ Window 0x224b70 7 p) (secretStores y.ram) u.ram := by
    rw [← b.mem]
    refine (copy.mono ?_).trans (last.mono ?_)
    all_goals intro p hp; unfold Window at *; omega
  have regs : KeepsRegs [0,1,2,6] y.regs u.regs :=
    ((b.keep.mono (by simp)).trans (keep.mono (by simp))).trans (c.keep.mono (by simp))
  refine ⟨c.pc,(regs 4 (by decide) (by decide)).trans a.sp,
    (regs 5 (by decide) (by decide)).trans ((a.keep 5 (by decide) (by decide)).trans bp),
    c.dx,?_,?_,?_,?_⟩
  · rw [written.load,secretStores_next]
    simp [Inside,Window]; intros; omega
  · intro j hj hi
    exact (regs j hj (by simp; omega)).trans (a.keep j hj (by simp; omega))
  · refine SecretNode.ofName a.clear written (name.frame last (by decide) ?_) ?_
    · intro p hp
      unfold Window at *
      omega
    · rw [c.mem]
      exact read_back _ _ _ rfl (by decide)
  · refine ((a.frame.mono ?_).trans ((secretStores_frame _).mono ?_)).trans (written.mono ?_)
    all_goals intro p hp; unfold Window at *; omega

theorem secret {x : View} (pc : x.pc = 0x203860) (sp : x.regs[4] = 0x123ff90)
    (bp : x.regs[5] = 0x123ffd0) (bx : x.regs[3] = 1) (dst : x.regs[15] = 0x224b70)
    (num : memLoad x.ram 0x4292e0 64 = 2) (vacant : memLoad x.ram 0x224b48 64 = 0) :
    GuardCert secretCost x (Secret x) := by
  refine (secretCall pc sp bx vacant).bind fun _ call =>
    (ColdGuard.Fill.run call.call (by direct_off_mac) (fun _ => by direct_off_mac)).bind fun y filled => ?_
  have a := secretCleared call filled num
  refine (secretWrite a).bind fun z b => ?_
  have base := (b.keep 15 (by decide) (by decide)).trans
    ((a.keep 15 (by decide) (by decide)).trans dst)
  refine (secretName b.pc b.index base).bind fun t h => ?_
  obtain ⟨ip,_,keep,name,copy⟩ := h
  have regs := (b.keep.mono (d := [0,1]) (by simp)).trans keep
  have next : memLoad t.ram 0x4292e0 64 = 3 := by
    rw [copy.load,b.mem,secretStores_next]
    simp [Inside,Window]; intros; omega
  have index := (regs 3 (by decide) (by decide)).trans
    ((a.keep 3 (by decide) (by decide)).trans bx)
  have unused := (regs 12 (by decide) (by decide)).trans a.unused
  have off := (regs 13 (by decide) (by decide)).trans a.offset
  exact (secretDone ip index unused off next).weaken fun _ c =>
    secretFinish a b bp keep name copy c

end Kernel.Proofs.Direct.Ramfs
