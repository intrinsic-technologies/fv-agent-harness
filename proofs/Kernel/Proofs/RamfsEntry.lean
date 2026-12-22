import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsEntryRoot
import Kernel.Proofs.RamfsEntryStack

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

def entryCost : Nat := (10 + 5) + (Fill.cost 0x2068 + 9)

theorem entryCost_eq : entryCost = 33217 := by decide

structure Entry (x y : View) : Prop where
  pc : y.pc = 0x203860
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  bx : y.regs[3] = 1
  dest : y.regs[15] = 0x224b70
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  len : memLoad y.ram 0x123ff98 64 = x.regs[3]
  savedBX : memLoad y.ram 0x123ffa8 64 = x.regs[3]
  saved12 : memLoad y.ram 0x123ffb0 64 = x.regs[12]
  saved13 : memLoad y.ram 0x123ffb8 64 = x.regs[13]
  saved14 : memLoad y.ram 0x123ffc0 64 = x.regs[14]
  saved15 : memLoad y.ram 0x123ffc8 64 = x.regs[15]
  savedBP : memLoad y.ram 0x123ffd0 64 = x.regs[5]
  ret : memLoad y.ram 0x123ffd8 64 = 0x20802d
  next : memLoad y.ram 0x4292e0 64 = 2
  hint : memLoad y.ram 0x4292e8 64 = 0
  root : Root y.ram
  frame : Frame (fun p => ¬ Window 0x123ff80 96 p ∧ ¬ Window 0x222ae0 0x2068 p ∧
    ¬ Window 0x4292e0 16 p) x.ram y.ram

def entryWrites (m : Ram) : Ram :=
  memStore (memStore (rootStores m) 0x4292e0 2#64) 0x4292e8 0#64

theorem entryWrites_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x222ae0 32 p ∧ ¬ Window 0x4292e0 16 p) m (entryWrites m) := by
  direct_frame [entryWrites,rootStores]

theorem entryWrites_root {m : Ram} (h : Bytes m 0x222ae0 0x2068 (fun _ => 0)) :
    Root (entryWrites m) := by
  have updates (n : Ram) : Frame (Window 0x222ae0 0x2068) n
      (memStore (memStore n 0x4292e0 2#64) 0x4292e8 0#64) := by direct_frame []
  exact (rootStores_ready h).frame (updates _)

structure EntryWritten (x y : View) : Prop where
  pc : y.pc = 0x203860
  sp : y.regs[4] = x.regs[4]
  bp : y.regs[5] = x.regs[5]
  bx : y.regs[3] = 1
  dest : y.regs[15] = 0x224b70
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  mem : y.ram = entryWrites x.ram

variable {x y z t : View}

theorem entryWrite (pc : x.pc = 0x203816) : GuardCert 9 x (EntryWritten x) := by
  apply GuardCert.atPc pc
  journal_rf_root_fields [pc]
  journal_rf_root_next [pc]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro j hj hi
    simp (disch := omega)
  · simp [entryWrites,rootStores]

theorem entryFinish (a : EntryFilling x y)
    (b : Fill.Post 0x123ff80 0x203816 0x222ae0 0x2068 y z) (c : EntryWritten z t) :
    Entry x t := by
  have filled : Bytes z.ram 0x222ae0 0x2068 (fun _ => 0) := by
    have h := b.filled
    rw [a.zero] at h
    exact h
  have after : Frame (fun p => ¬ Window 0x123ff80 8 p ∧ ¬ Window 0x222ae0 0x2068 p ∧
      ¬ Window 0x4292e0 16 p) (entryStack x) t.ram := by
    rw [← a.mem,c.mem]
    refine (b.frame.mono ?_).trans ((entryWrites_frame _).mono ?_)
    · intro p hp
      exact ⟨hp.2.1,hp.1⟩
    · intro p hp
      exact ⟨fun w => hp.2.1 ⟨w.1,by have := w.2; omega⟩,hp.2.2⟩
  have st := (entryStack_saved x).frame (after.mono (by
    intro p hp
    unfold Window at *
    omega))
  refine ⟨c.pc,c.sp.trans b.sp,c.bp.trans ((b.regs 5 (by decide) (by decide)).trans a.bp),
    c.bx,c.dest,?_,st.len,st.savedBX,st.saved12,st.saved13,st.saved14,st.saved15,
    st.savedBP,st.ret,?_,?_,?_,?_⟩
  · intro j hj hi
    exact (c.high j hj hi).trans ((b.regs j hj (by simp; omega)).trans (a.high j hj hi))
  · rw [c.mem]
    direct_readback [entryWrites]
  · rw [c.mem]
    direct_readback [entryWrites]
  · rw [c.mem]
    exact entryWrites_root filled
  · refine ((entryStack_frame x).mono (fun _ h => h.1)).trans (after.mono ?_)
    intro p hp
    exact ⟨fun w => hp.1 ⟨w.1,by have := w.2; omega⟩,hp.2⟩

theorem enter {x : View} (pc : x.pc = 0x208025) (sp : x.regs[4] = 0x123ffe0) :
    GuardCert entryCost x (Entry x) :=
  ((entryPush pc sp).bind (fun _ push => entryCall push)).bind fun _ a =>
    (ColdGuard.Fill.run a.call (by direct_off_mac) (fun _ => by direct_off_mac)).bind fun _ b =>
      (entryWrite b.pc).weaken fun _ c => entryFinish a b c

end Kernel.Proofs.Direct.Ramfs
