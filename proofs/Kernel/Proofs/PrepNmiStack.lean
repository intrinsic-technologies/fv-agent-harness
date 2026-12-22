import Kernel.Proofs.InterruptFrameRead
import Kernel.Proofs.PrepNmiFrame

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [inst : Bindings] [mm : MemoryModel Ram] [dm : DataModel Ram]
variable {early : Bool} {s : Cpu} {a : Addr} {b : Cpu}

structure StackReady (early : Bool) (s : Cpu) : Prop where
  model : MemoryModel.ModelReady s
  cs : s.CS = kcs
  stack : s.SS.is_stack = some true
  env : Walk.PlatformControls inst
  readable : ∀ {t : Cpu} {i n : Nat} {v : BitVec n}, i ≤ 32 → (n = 16 ∨ n = 64) →
    BusMemory.ValueAt t.external (slot early i) v → DataReadable t (slot early i) (n / 8)
  writable : ∀ {t : Cpu} {i : Nat}, i ≤ 32 → Backed early t.external →
    DataWritable t (slot early i) 8

theorem StackReady.data (h : StackReady early s) : DataModel.DataReady s :=
  DataModel.modelReady_dataReady h.model

theorem StackReady.lma (h : StackReady early s) : s.IA32_EFER.LMA = 1 :=
  DataModel.dataReady_lma h.data

theorem StackReady.after_load (h : StackReady early s) : StackReady early (dataAccess s "load") :=
  ⟨MemoryModel.modelReady_of_fixedPart h.model rfl rfl,h.cs,h.stack,h.env,h.readable,h.writable⟩

def afterReads (s : Cpu) : Nat → Cpu
  | 0 => s
  | k+1 => dataAccess (afterReads s k) "load"

abbrev Logical (s : Cpu) (a : Addr) {n : Nat} (v : BitVec n) : Prop :=
  (Logical_Mem_Read (nullDataSegment s.SS) a n .Memory_Read .Normal_Alignment false).run s =
    (.ok v,dataAccess s "load")

abbrev Pop (s : Cpu) (a : Addr) {n : Nat} (v : BitVec n) : Prop :=
  (Pop_Stack s.SS a n 64).run s = (.ok (v,(a + 8 : BitVec 64)),dataAccess s "load")

theorem logical {n : Nat} {v : BitVec n} {i : Nat} (hc : StackReady early s)
    (h : BusMemory.ValueAt s.external (slot early i) v) (width : n = 16 ∨ n = 64)
    (hi : i ≤ 32) : Logical s (slot early i) v := by
  have ss := DataModel.modelReady_segments hc.model true
  have seg := SegAccess.nullData s.SS ss.1 ss.2 (slot early i)
  have ready := hc.readable (t := s) hi width h
  have read := logicalMemRead_run_seg s hc.data _ _ _ seg n (by omega)
    .Memory_Read (.inl rfl) ready.low ready.mem
  unfold Logical
  rw [read]
  change (Except.ok (memLoad s.external (slot early i) n), dataAccess s "load") = _
  rw [h.ram (by omega)]

theorem pop_of_logical {n : Nat} {v : BitVec n} (hc : StackReady early s)
    (width : n = 16 ∨ n = 64) (read : Logical s a v) : Pop s a v := by
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.lma
  have legal : ((n : Int) == 16 || (n : Int) == 32 || (n : Int) == 64) = true := by
    rcases width with rfl | rfl <;> decide
  unfold Pop Pop_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,legal,beq_self_eq_true,Bool.or_true,
    assert_of_true,pure_bind,hc.stack]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := true) rfl).trans ?_
  refine (specM_bind_run _ _ (s := s) (t := s) (value := ()) rfl).trans ?_
  refine (specM_bind_run _ _ (stackAddressSize_run_of_stack s _ hc.stack mode)).trans ?_
  refine (specM_bind_run (Std.Integer.Positive_Divide 64 8 :
    X86.Runtime.SpecM X86.Exception Cpu Int) _ (s := s) rfl).trans ?_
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

structure Pops (early : Bool) (b : X86.State Ram) (s : Cpu) : Prop where
  rip : Pop s (slot early 0) b.RIP
  cs : Pop s (slot early 8) b.CS.selector
  flags : Pop s (slot early 16) (expectedNmiSavedRflags b)
  rsp : Pop s (slot early 24) (regRsp b)
  ss : Pop s (slot early 32) b.SS.selector

theorem Saved.pops (h : Saved early b s.external) (hc : StackReady early s) : Pops early b s :=
  ⟨pop_of_logical hc (by decide) (logical hc h.rip (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc (InterruptFrame.selector h.cs) (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc h.flags (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc h.rsp (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc (InterruptFrame.selector h.ss) (by decide) (by decide))⟩

theorem Saved.after_reads (h : Saved early b s.external) (hc : StackReady early s) (k : Nat) :
    StackReady early (afterReads s k) ∧ Saved early b (afterReads s k).external := by
  induction k with
  | zero => exact ⟨hc,h⟩
  | succ k ih => exact ⟨ih.1.after_load,ih.2⟩

theorem Saved.pops_after (h : Saved early b s.external) (hc : StackReady early s) (k : Nat) :
    Pops early b (afterReads s k) := by
  obtain ⟨hc',h'⟩ := h.after_reads hc k
  exact h'.pops hc'

omit inst mm dm in
theorem Tables.after_reads (h : Tables early s) (k : Nat) : Tables early (afterReads s k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.transfer_eq rfl rfl

end Kernel.Proofs.Direct.PrepNmi
