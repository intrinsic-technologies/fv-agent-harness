import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsSites
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

def entryPushes (x : View) : Ram :=
  let m := memStore x.ram 0x123ffd8 0x20802d#64
  let m := memStore m 0x123ffd0 x.regs[5]
  let m := memStore m 0x123ffc8 x.regs[15]
  let m := memStore m 0x123ffc0 x.regs[14]
  let m := memStore m 0x123ffb8 x.regs[13]
  let m := memStore m 0x123ffb0 x.regs[12]
  memStore m 0x123ffa8 x.regs[3]

def entryStack (x : View) : Ram :=
  memStore (memStore (entryPushes x) 0x123ff98 x.regs[3]) 0x123ff88 0x203816#64

structure EntrySaved (x : View) (m : Ram) : Prop where
  len : memLoad m 0x123ff98 64 = x.regs[3]
  savedBX : memLoad m 0x123ffa8 64 = x.regs[3]
  saved12 : memLoad m 0x123ffb0 64 = x.regs[12]
  saved13 : memLoad m 0x123ffb8 64 = x.regs[13]
  saved14 : memLoad m 0x123ffc0 64 = x.regs[14]
  saved15 : memLoad m 0x123ffc8 64 = x.regs[15]
  savedBP : memLoad m 0x123ffd0 64 = x.regs[5]
  ret : memLoad m 0x123ffd8 64 = 0x20802d

variable {x y z : View}

theorem entryStack_saved (x : View) : EntrySaved x (entryStack x) := by
  constructor <;> direct_readback [entryStack,entryPushes]

theorem entryStack_frame (x : View) :
    Frame (fun p => ¬ Window 0x123ff80 96 p) x.ram (entryStack x) := by
  direct_frame [entryStack,entryPushes]

theorem EntrySaved.frame {m n : Ram} (h : EntrySaved x m)
    (f : Frame (Window 0x123ff98 72) m n) : EntrySaved x n := by
  have keep (a : Addr) (lo : 0x123ff98 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ffe0) :
      memLoad n a 64 = memLoad m a 64 := by
    apply f.load
    change Inside _ _ 8
    unfold Inside Window
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  exact ⟨
    (keep 0x123ff98 (by decide) (by decide)).trans h.len,
    (keep 0x123ffa8 (by decide) (by decide)).trans h.savedBX,
    (keep 0x123ffb0 (by decide) (by decide)).trans h.saved12,
    (keep 0x123ffb8 (by decide) (by decide)).trans h.saved13,
    (keep 0x123ffc0 (by decide) (by decide)).trans h.saved14,
    (keep 0x123ffc8 (by decide) (by decide)).trans h.saved15,
    (keep 0x123ffd0 (by decide) (by decide)).trans h.savedBP,
    (keep 0x123ffd8 (by decide) (by decide)).trans h.ret⟩

structure EntryPushed (x y : View) : Prop where
  pc : y.pc = 0x203801
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  arg : y.regs[7] = x.regs[3]
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  mem : y.ram = entryPushes x

theorem entryPush (pc : x.pc = 0x208025) (sp : x.regs[4] = 0x123ffe0) :
    GuardCert 10 x (EntryPushed x) := by
  apply GuardCert.atPc pc
  journal_rf_enter [sp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · intro j hj hi
    simp (disch := omega)
  · simp [entryPushes]

structure EntryFilling (x y : View) : Prop where
  call : Fill.Caller 0x123ff80 0x203816 0x222ae0 0x2068 y
  bp : y.regs[5] = 0x123ffd0
  zero : Fill.value y = 0
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  mem : y.ram = entryStack x

theorem entryCall (h : EntryPushed x y) : GuardCert 5 y (EntryFilling x) := by
  apply GuardCert.atPc h.pc
  journal_rf_root_call [h.sp,h.bp,h.arg]
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,by decide,?_⟩,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp
  · simp [bump]
  · intro _
    direct_bounds
  · direct_bounds
  · intro _
    decide
  · simp [h.sp,word64_at]
  · simp [h.bp]
  · simp [Fill.value,Form.xor_self] <;> rfl
  · intro j hj hi
    simp (disch := omega) [h.high]
  · simp [entryStack,h.mem,h.sp,h.bp,h.arg]

end Kernel.Proofs.Direct.Ramfs
