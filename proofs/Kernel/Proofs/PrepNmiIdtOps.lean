import Kernel.Proofs.PrepNmiIdtBytes
import Kernel.Proofs.MoveWide
import Kernel.Proofs.PrepCertRegisters
import Kernel.Proofs.NicExecForms

noncomputable section

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev index (v : Fin 32) := BitVec.ofNat 64 v.val
abbrev offset (v : Fin 32) := BitVec.ofNat 64 (16 * v.val)
def tableMode := AddrMode.abs (some 1) 3 0x20c2a8
def patchMode := AddrMode.abs none 0 0x1201024
def storeMode (high : Bool) := AddrMode.base 6 (.d32 (if high then 0x1201008 else 0x1201000))
def storeReg (high : Bool) : BitVec 3 := if high then 0 else 2
def storePc (high : Bool) : Addr := if high then 0x2002c8 else 0x2002bd
def dst (v : Fin 32) (high : Bool) : Addr := if high then dest v + 8 else dest v

def load (v : Fin 32) : Form where
  bytes := [0x48,0x8b,0x04,0xcd,0xa8,0xc2,0x20,0x00]
  book := record 8 .load
  guard x := x.reg 1 = index v
  eval x _ := ⟨x.pc+8,x.put 0 (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v),x.flags,.none⟩

def store (v : Fin 32) (high : Bool) : Form where
  bytes := 0x48 :: 0x89 :: (storeMode high).modrm (storeReg high) :: (storeMode high).tail
  book := record 7 .store
  guard x := x.reg 6 = offset v
  eval x _ := ⟨x.pc+7,x.regs,x.flags,
    .store (dst v high) (x.reg (Form.operandReg 0x48 (storeReg high)))⟩

def patch : Form where
  bytes := [0xc6,0x04,0x25,0x24,0x10,0x20,0x01,0x02]
  book := record 8 .store
  guard _ := True
  eval x _ := ⟨x.pc+8,x.regs,x.flags,.store 0x1201024 (2#8)⟩

def RawRun (pc : Addr) (op : Form) : Prop :=
  ∀ [Bindings] (s : Cpu), PrepCert.CpuInput s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    GrubBoot.Backed s.external ⟨0x100000,0x3ff00000⟩ → s.RIP = pc →
    op.guard (PrepCert.project s) →
    ∃ t : Cpu, ∃ q : Sample, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (PrepCert.erase s) ∧
      PrepCert.Realizes s t (op.eval (PrepCert.project s) q)

theorem mode_index (s : Cpu) (v : Fin 32) (h : s.GPR[1] = index v) :
    tableMode.addrAt s 8 = source v := by
  have eq : ∀ i : Fin 32, (index i <<< 3) + 0x20c2a8 = source i := by decide
  simp only [tableMode,AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,Operand.read_reg64]
  change (s.GPR[1] <<< 3) + 0x20c2a8 = _
  rw [h,eq]

theorem mode_store (s : Cpu) (v : Fin 32) (high : Bool) (h : s.GPR[6] = offset v) :
    (storeMode high).addrAt s 7 = dst v high := by
  have eq : ∀ i : Fin 32, ∀ b : Bool, offset i +
      (if b then (0x1201008 : Addr) else 0x1201000) = dst i b := by decide
  simp only [storeMode,AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,Operand.read_reg64]
  cases high
  · change s.GPR[6] + 0x1201000 = _
    rw [h]
    exact eq v false
  · change s.GPR[6] + 0x1201008 = _
    rw [h]
    exact eq v true

theorem dst_range (v : Fin 32) (high : Bool) :
    0x1201000 ≤ (dst v high).toNat ∧ (dst v high).toNat + 8 ≤ 0x1201200 := by
  have lo := dest_nat v
  have hi := upper_nat v
  cases high <;> simp only [dst,Bool.false_eq_true,↓reduceIte] <;> omega

theorem writable [Bindings] {s : Cpu} {a : Addr} {n : Nat}
    (back : GrubBoot.Backed s.external ⟨0x100000,0x3ff00000⟩)
    (bounds : 0x1201000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1201200) :
    DataWritable s a n := by
  refine ⟨show a.toNat + n ≤ 2^30 by omega,⟨⟨by omega,.inr (by omega)⟩,?_⟩,?_⟩
  · intro i hi
    apply back
    change 0x100000 ≤ (a + BitVec.ofNat 64 i).toNat ∧
      (a + BitVec.ofNat 64 i).toNat < 0x100000 + 0x3ff00000
    rw [addr_sum _ _ (by omega)]
    omega
  · change Apart BootPT.used a n
    refine ⟨by omega,fun p hp => ?_⟩
    have := hp.area
    unfold BootPT.area at this
    omega

theorem load_code : Encoded 0x20026d
    (0x48 :: 0x8b :: tableMode.modrm 0 :: tableMode.tail) := by decide +kernel

theorem store_code (b : Bool) : Encoded (storePc b)
    (0x48 :: 0x89 :: (storeMode b).modrm (storeReg b) :: (storeMode b).tail) := by
  cases b <;> decide +kernel

theorem patch_code : Encoded 0x2002d7
    (0xc6 :: patchMode.modrm 0 :: (patchMode.tail ++ immBytes 8 2)) := by decide +kernel

theorem load_run (v : Fin 32) : RawRun 0x20026d (load v) := by
  intro inst s h _ _ pc g
  have a := h.armed
  have ea := mode_index s v g
  obtain ⟨cfg, im⟩ := h.code
  letI := cfg
  have word : BusMemory.ValueAt s.external (source v) (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) := source_word im v
  have bound := source_nat v
  have rd : DataReadable s (tableMode.addrAt s 8) 8 := by
    rw [ea]
    exact ⟨show (source v).toNat + 8 ≤ 2^30 by omega,⟨by omega,.inr (by omega)⟩,word.present⟩
  have enc := load_code
  rw [← pc] at enc
  have hr : RexWPrefix (0x48 : UInt8).toBitVec := by unfold RexWPrefix; decide
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [0x48]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) 0 tableMode
    (by unfold tableMode AddrMode.Valid; decide)
    (by rw [sc]; exact (AddrContext.rex _ _ tableMode rfl rfl).toSeg)
    (h.encodedAt enc) (h.low enc) (by rw [sc]; exact rd)
  simp only [sc] at step
  refine ⟨_,⟨s.oracle,0⟩,step,rfl,rfl,PrepCert.advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change Vector.set s.GPR (gprIndex 0)
    (mergeGPR 64 (memLoad s.external (tableMode.addrAt s 8) 64) s.GPR[gprIndex 0]) = _
  rw [ea,word.ram (by decide),mergeGPR_64]
  rfl

theorem store_run (v : Fin 32) (high : Bool) : RawRun (storePc high) (store v high) := by
  intro inst s h _ bank pc g
  have a := h.armed
  let am := storeMode high
  let r := storeReg high
  have ea := mode_store s v high g
  have hw : DataWritable s (am.addrAt s 7) 8 := by
    unfold am
    rw [ea]
    exact writable bank (dst_range v high)
  have enc := store_code high
  rw [← pc] at enc
  have hr : RexWPrefix (0x48 : UInt8).toBitVec := by unfold RexWPrefix; decide
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [0x48]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am
    (by unfold am storeMode AddrMode.Valid; cases high <;> decide)
    (by rw [sc]; exact (AddrContext.rex _ _ am rfl rfl).toSeg)
    (h.encodedAt enc) (h.low enc)
    (by rw [sc]; exact hw)
  simp only [sc] at step
  refine ⟨_,⟨s.oracle,0⟩,step,rfl,rfl,PrepCert.advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  change memStore s.external ((storeMode high).addrAt s 7)
    ((Operand.reg (Form.operandReg 0x48 r) : Operand 64).read s) = _
  rw [ea,Operand.read_reg64]
  rfl

theorem patch_run : RawRun 0x2002d7 patch := by
  intro inst s h _ bank pc _
  have a := h.armed
  have enc := patch_code
  rw [← pc] at enc
  have hw : DataWritable s 0x1201024 1 := writable bank (by decide)
  have step := IRQ.Library.X86Proofs.mov_m8_imm8_step s a patchMode
    (by unfold patchMode AddrMode.Valid; decide) rfl rfl 2
    (h.encodedAt enc) (h.low enc) hw
  refine ⟨_,⟨s.oracle,0⟩,step,rfl,rfl,PrepCert.advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  rfl

end Kernel.Proofs.Direct.PrepNmi.Idt
