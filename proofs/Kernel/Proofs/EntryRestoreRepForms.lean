import Kernel.Proofs.Memory
import X86Proofs.Program.ReadWrite.RepString

namespace Kernel.Proofs.Direct.EntryRestore.Rep
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Platform

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

def stored (p : Addr) {σ : Type} [PhysicalMemory σ] (n : Nat) (t : X86.State σ) :=
  let u := (Operand.mem p : Operand n).write (dataAccess t "store")
    ((Operand.reg 0 : Operand n).read t)
  rdi.write u (rdi.read t + BitVec.ofNat 64 (n / 8))

def MappedWrite (p : Addr) {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] (n : Nat) (t : X86.State σ) : Prop :=
  (Logical_Mem_Write (size := n) (nullDataSegment t.ES) (rdi.read t)
    ((Operand.reg 0 : Operand n).read t) .Normal_Alignment false false .Memory_Type_Unknown
    false).run t = (.ok (), (Operand.mem p : Operand n).write (dataAccess t "store")
      ((Operand.reg 0 : Operand n).read t))

variable {p : Addr}

theorem operation {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] (t : X86.State σ)
    (hmode : In64BitMode t) (n : Nat) (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (ctx : Instruction_Context) (hdf : DirectionFlagClear t.RFLAGS) (hwrite : MappedWrite p n t) :
    (X86.Instructions.Operations.STORE_STRING 64 n ctx).run t = (.ok (),stored p n t) := by
  unfold MappedWrite at hwrite
  unfold X86.Instructions.Operations.STORE_STRING
  have hn64 : (n : Int) ≤ 64 := by rcases hn with rfl | rfl | rfl | rfl <;> decide
  simp only [bitSliceGet_zero (N := (n : Int)) (by omega) hn64, Int.toNat_natCast,
    bitSlice_get_bits_self]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, pure_bind]
    refine (specM_bind_run _ _ (rax_run _)).trans ?_
    refine (specM_bind_run _ _ hmode).trans ?_
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ (get_run t)]
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (rdi_run t)).trans ?_
    refine (specM_bind_run _ _ (zeroExtend64_run _ _)).trans ?_
    refine (specM_bind_run _ _ hwrite).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (directionFlag_run _ ?_)).trans ?_
    · exact hdf
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (specM_bind_run _ _ (rdi_run _)).trans ?_
    refine (specM_bind_run _ _ (addInt64_run _ _ _)).trans ?_
    refine (writeRDI64_run _ _).trans ?_
    simp only [stored, Operand.read_reg_write_mem, Operand.read_reg_dataAccess]
    rfl

theorem rep_stosq_mapped {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [Translate_Linear_To_Physical.Semantics σ] (hstride : Prelude.UnitStringStride inst)
    (t : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (hmode : In64BitMode t)
    (haddr : ctx.address_size = 64)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false)
    (hw : ctx.rex_w = 1)
    (hdf : DirectionFlagClear t.RFLAGS) (hcount : rcx.read t ≠ 0)
    (hwr : MappedWrite p 64 { t with Next_IP := ip }) :
    (X86.Instructions.REP_STOSQ_0 ip ctx).run t =
      (.ok (), X86Proofs.repCount (stored p 64 { t with Next_IP := ip })) := by
  have hop := operation { t with Next_IP := ip }
    (hmode.of_cs_lma_eq rfl rfl) 64 (by decide) ctx hdf hwr
  have hnz : (X86.Runtime.Unsigned (rcx.read { t with Next_IP := ip }) == (0 : Int)) = false := by
    simp only [x86_runtime, beq_eq_false_iff_ne]
    intro he
    exact hcount (BitVec.eq_of_toNat_eq (by simpa using he))
  have hpos : (0 : Int) < X86.Runtime.Unsigned (rcx.read { t with Next_IP := ip }) := by
    rw [unsigned_eq]
    have := BitVec.toNat_ne_iff_ne.mpr hcount
    simp at this ⊢
    omega
  have hsub (a : X86.State σ) (v : BitVec 64) :
      (liftM (Std.Bits.Subtract_int (n := 64) v 1) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run a = (.ok (v - 1), a) := rfl
  have hzero (a : X86.State σ) (v : BitVec 64) :
      (liftM (Std.Bits.Is_Zero (size := 64) v) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) Bool).run a = (.ok (v == 0#64), a) := rfl
  have hc : { ctx with address_size := 64 } = ctx := by cases ctx; simp_all
  rw [← hc] at hop ⊢
  unfold X86.Instructions.REP_STOSQ_0
  simp only [hrex2, hlock, hw, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte,
    show ((1 : BitVec 1) == 0) = false from rfl]
  rw [specM_bind_run (modify (fun a : X86.State σ => { a with Next_IP := ip })) _ (s := t) rfl]
  simp only [show decide ((64 : Int) ≤ 64) = true from rfl,
    show decide ((0 : Int) ≤ 64) = true from rfl, assert_of_true, pure_bind, bind_assoc,
    bitSlice_get_bits_self]
  rw [specM_bind_run _ _ (rcx_run _)]
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ (getRepeatStringStride_run hstride _ 64 _ hpos)]
  simp only [show X86.Runtime.intRange 0 ((1 : Int) - 1) = [0] from rfl, List.forIn_cons,
    List.forIn_nil, bind_assoc]
  refine (specM_bind_run _ _ hop).trans ?_
  rw [specM_bind_run _ _ (rcx_run _)]
  rw [specM_bind_run _ _ (hsub _ _), specM_bind_run _ _ (writeRCX64_run _ _)]
  simp only [pure_bind]
  rw [specM_bind_run _ _ (rcx_run _)]
  rw [specM_bind_run _ _ (hzero _ _), rcx_read_write]
  rfl

theorem rep_stosb_mapped {σ : Type} [PhysicalMemory σ] [inst : Bindings]
    [Translate_Linear_To_Physical.Semantics σ] (hstride : Prelude.UnitStringStride inst)
    (t : X86.State σ) (ip : BitVec 64) (ctx : Instruction_Context)
    (hmode : In64BitMode t)
    (haddr : ctx.address_size = 64)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false)
    (hdf : DirectionFlagClear t.RFLAGS) (hcount : rcx.read t ≠ 0)
    (hwr : MappedWrite p 8 { t with Next_IP := ip }) :
    (X86.Instructions.REP_STOSB_0 ip ctx).run t =
      (.ok (), X86Proofs.repCount (stored p 8 { t with Next_IP := ip })) := by
  have hop := operation { t with Next_IP := ip }
    (hmode.of_cs_lma_eq rfl rfl) 8 (by decide) ctx hdf hwr
  have hnz : (X86.Runtime.Unsigned (rcx.read { t with Next_IP := ip }) == (0 : Int)) = false := by
    simp only [x86_runtime, beq_eq_false_iff_ne]
    intro he
    exact hcount (BitVec.eq_of_toNat_eq (by simpa using he))
  have hpos : (0 : Int) < X86.Runtime.Unsigned (rcx.read { t with Next_IP := ip }) := by
    rw [unsigned_eq]
    have := BitVec.toNat_ne_iff_ne.mpr hcount
    simp at this ⊢
    omega
  have hsub (a : X86.State σ) (v : BitVec 64) :
      (liftM (Std.Bits.Subtract_int (n := 64) v 1) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run a = (.ok (v - 1), a) := rfl
  have hzero (a : X86.State σ) (v : BitVec 64) :
      (liftM (Std.Bits.Is_Zero (size := 64) v) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) Bool).run a = (.ok (v == 0#64), a) := rfl
  have hc : { ctx with address_size := 64 } = ctx := by cases ctx; simp_all
  rw [← hc] at hop ⊢
  unfold X86.Instructions.REP_STOSB_0
  simp only [hrex2, hlock, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run (modify (fun a : X86.State σ => { a with Next_IP := ip })) _ (s := t) rfl]
  simp only [show decide ((64 : Int) ≤ 64) = true from rfl,
    show decide ((0 : Int) ≤ 64) = true from rfl, assert_of_true, pure_bind, bind_assoc,
    bitSlice_get_bits_self]
  rw [specM_bind_run _ _ (rcx_run _)]
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run _ _ (getRepeatStringStride_run hstride _ 8 _ hpos)]
  simp only [show X86.Runtime.intRange 0 ((1 : Int) - 1) = [0] from rfl, List.forIn_cons,
    List.forIn_nil, bind_assoc]
  refine (specM_bind_run _ _ hop).trans ?_
  rw [specM_bind_run _ _ (rcx_run _)]
  rw [specM_bind_run _ _ (hsub _ _), specM_bind_run _ _ (writeRCX64_run _ _)]
  simp only [pure_bind]
  rw [specM_bind_run _ _ (rcx_run _)]
  rw [specM_bind_run _ _ (hzero _ _), rcx_read_write]
  rfl

end Kernel.Proofs.Direct.EntryRestore.Rep
