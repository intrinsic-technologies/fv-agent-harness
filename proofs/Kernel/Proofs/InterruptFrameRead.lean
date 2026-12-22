import Kernel.Proofs.InterruptFrameMemory
import X86Proofs.Program.ReadWrite.Stack

namespace Kernel.Proofs.Direct.InterruptFrame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {b : X86.State Ram} {s : BusCpu} {a : Addr}

theorem selector {m : Ram} {v : BitVec 16} (h : WordAt m a (v.zeroExtend 64)) :
    BusMemory.ValueAt m a v := by
  have word : BusMemory.ValueAt m a (v.zeroExtend 64) := h
  intro i hi
  rw [word i (by omega)]
  simp [storedByte]
  have := v.isLt
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2^64)]

section Read
variable [inst : Bindings]

abbrev Logical (s : BusCpu) (a : Addr) {n : Nat} (v : BitVec n) : Prop :=
  (Logical_Mem_Read (nullDataSegment s.SS) a n .Memory_Read .Normal_Alignment false).run s =
    (.ok v,dataAccess s "load")

abbrev Pop (s : BusCpu) (a : Addr) {n : Nat} (v : BitVec n) : Prop :=
  (Pop_Stack s.SS a n 64).run s = (.ok (v,(a + 8 : BitVec 64)),dataAccess s "load")

theorem logical {n : Nat} {v : BitVec n} (hc : EntryCore inst s)
    (h : BusMemory.ValueAt s.external.ram a v) (width : n = 16 ∨ n = 64)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + n / 8 ≤ 2^30) : Logical s a v := by
  have seg := SegAccess.nullData s.SS (hc.seg true).1 (hc.seg true).2 a
  have ready := h.readable low.1 low.2 (s := s)
  have read := logicalMemRead_run_seg s hc.flat _ a a seg n (by omega)
    .Memory_Read (.inl rfl) ready.low ready.mem
  unfold Logical
  rw [read]
  change (Except.ok (memLoad s.external a n), dataAccess s "load") = _
  rw [h.load (by omega) low.2]

theorem pop_of_logical {n : Nat} {v : BitVec n} (hc : EntryCore inst s)
    (width : n = 16 ∨ n = 64) (read : Logical s a v) : Pop s a v := by
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.machine.lma
  have legal : ((n : Int) == 16 || (n : Int) == 32 || (n : Int) == 64) = true := by
    rcases width with rfl | rfl <;> decide
  unfold Pop Pop_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,legal,beq_self_eq_true,Bool.or_true,
    assert_of_true,pure_bind,hc.stack]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := true) rfl).trans ?_
  refine (specM_bind_run _ _ (s := s) (t := s) (value := ()) rfl).trans ?_
  refine (specM_bind_run _ _ (stackAddressSize_run_of_stack s _ hc.stack mode)).trans ?_
  refine (specM_bind_run (Std.Integer.Positive_Divide 64 8 :
    X86.Runtime.SpecM X86.Exception BusCpu Int) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ mode).trans ?_
  refine (specM_bind_run (liftM (Null_Segment s.SS)) _ (s := s) (t := s)
    (value := nullDataSegment s.SS) rfl).trans ?_
  refine (specM_bind_run (X86.Runtime.requireSliceLow a 0 64) _ (s := s) (t := s)
    (value := a) (requireSliceLow_full_run s a)).trans ?_
  refine (specM_bind_run (Std.Bits.Zero_Extend (source_size := 64) a 64) _ (s := s) (t := s)
    (value := a) (zeroExtend_full_run s a)).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  refine (specM_bind_run _ _ (s := dataAccess s "load") (t := dataAccess s "load")
    (value := (a + 8 : BitVec 64)) rfl).trans ?_
  simp only [show ((64 : Int) == 16) = false from rfl,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (requireSliceLow_full_run _ _)).trans ?_
  exact (specM_bind_run _ _ (zeroExtend_full_run _ _)).trans rfl

structure Reads (b : X86.State Ram) (s : BusCpu) : Prop where
  rip : Logical s 0x1208fd8 b.RIP
  cs : Logical s 0x1208fe0 b.CS.selector
  flags : Logical s 0x1208fe8 (expectedNmiSavedRflags b)
  rsp : Logical s 0x1208ff0 (regRsp b)
  ss : Logical s 0x1208ff8 b.SS.selector
  csWord : Logical s 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  ssWord : Logical s 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)

theorem Saved.reads (h : Saved b s.external.ram) (hc : EntryCore inst s) : Reads b s :=
  ⟨logical hc h.rip (by decide) (by decide),
   logical hc (selector h.cs) (by decide) (by decide),
   logical hc h.flags (by decide) (by decide),
   logical hc h.rsp (by decide) (by decide),
   logical hc (selector h.ss) (by decide) (by decide),
   logical hc h.cs (by decide) (by decide),
   logical hc h.ss (by decide) (by decide)⟩

structure Pops (b : X86.State Ram) (s : BusCpu) : Prop where
  rip : Pop s 0x1208fd8 b.RIP
  cs : Pop s 0x1208fe0 b.CS.selector
  flags : Pop s 0x1208fe8 (expectedNmiSavedRflags b)
  rsp : Pop s 0x1208ff0 (regRsp b)
  ss : Pop s 0x1208ff8 b.SS.selector

theorem Reads.pops (h : Reads b s) (hc : EntryCore inst s) : Pops b s :=
  ⟨pop_of_logical hc (by decide) h.rip,pop_of_logical hc (by decide) h.cs,
   pop_of_logical hc (by decide) h.flags,pop_of_logical hc (by decide) h.rsp,
   pop_of_logical hc (by decide) h.ss⟩

theorem Saved.pops (h : Saved b s.external.ram) (hc : EntryCore inst s) : Pops b s :=
  (h.reads hc).pops hc

theorem after_load (hc : EntryCore inst s) : EntryCore inst (dataAccess s "load") :=
  hc.transfer_eq rfl rfl

def afterReads (s : BusCpu) : Nat → BusCpu
  | 0 => s
  | k+1 => dataAccess (afterReads s k) "load"

theorem Saved.after_reads (h : Saved b s.external.ram) (hc : EntryCore inst s) (k : Nat) :
    EntryCore inst (afterReads s k) ∧ Saved b (afterReads s k).external.ram := by
  induction k with
  | zero => exact ⟨hc,h⟩
  | succ k ih => exact ⟨after_load ih.1,ih.2⟩

theorem Saved.pops_after (h : Saved b s.external.ram) (hc : EntryCore inst s) (k : Nat) :
    Pops b (afterReads s k) := by
  obtain ⟨hc',h'⟩ := h.after_reads hc k
  exact h'.pops hc'

end Read

end Kernel.Proofs.Direct.InterruptFrame
