import Kernel.Proofs.HighCert

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def Mapped (s : BusCpu) := s.CR3 = 0x1a00000 ∧ BootPT.Ready s.external.ram

theorem Input.mapped [Bindings] {s : BusCpu} (h : Input s) : Mapped s := ⟨h.root,h.tables⟩

theorem logicalRead [Bindings] (s : BusCpu) (h : DataModel.DataReady s) (seg : Segment)
    (off lin : Addr) (hseg : SegAccess seg off lin) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (p : Addr) (root : Mapped s)
    (hr : Read s.external.ram lin p (n/8)) :
    (Logical_Mem_Read seg off n .Memory_Read .Normal_Alignment false).run s =
      (.ok ((Operand.mem p : Operand n).read s), dataAccess s "load") := by
  rcases hr.mapping with high | ⟨rfl,low⟩
  · rw [show (Operand.mem p : Operand n).read s = memLoad s.external.ram p n from high.load _]
    exact high.logical_read h root.1 root.2 hseg (by omega) hr.present _ (.inl rfl) _
      (AlignmentOk.normal _ _)
  · exact logicalMemRead_run_seg s h seg off _ hseg n hn _ (.inl rfl)
      low.1 ⟨low.2.1,hr.present⟩

theorem logicalWrite [Bindings] (s : BusCpu) (h : DataModel.DataReady s) (seg : Segment)
    (off lin : Addr) (hseg : SegAccess seg off lin) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (v : BitVec n) (p : Addr)
    (root : Mapped s) (hw : Store s.external.ram lin p (n/8)) :
    (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false
      .Memory_Type_Unknown false).run s =
      (.ok (), (Operand.mem p : Operand n).write (dataAccess s "store") v) := by
  rcases hw.mapping with high | ⟨rfl,low⟩
  · exact high.logical_write h root.1 root.2 hseg (by omega) v hw.present _
      (AlignmentOk.normal _ _)
  · exact logicalMemWrite_run_seg s h seg off _ hseg n hn v low.1 ⟨low.2.1,hw.present⟩

theorem Region.busLoad {s : BusCpu} {a p : Addr} {n : Nat}
    (hr : Read s.external.ram a p (n/8)) : memLoad s.external p n = memLoad s.external.ram p n := by
  rcases hr.mapping with high | ⟨_,low⟩
  · exact high.load _
  · exact BusMemory.load_ram _ _ _ low.1

theorem mov_m8_r8_form [Bindings] {asz : Int} (s t : BusCpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hreg : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_r4 ctx.rex_r3 reg).toNat < 4)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (p : Addr) (root : Mapped t) (hw : Store t.external.ram lin p 1) :
    (X86.Instructions.MOV_MEMb_GPR8_1 ip ctx mod reg rm).run s =
      let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "store") (.mem p : Operand 8) (movSpec (src.read t))
        next) := by
  have hcontext :
      {ctx with address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hwrite := logicalWrite (withNextIP t next)
    (DataModel.dataReady_of_fixedPart ht rfl rfl) seg addr lin hseg 8 (by decide)
    ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 8).read t) p root hw
  unfold X86.Instructions.MOV_MEMb_GPR8_1
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with (readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex hreg) hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

theorem movzx_r_m8_form [Bindings] {asz : Int} (s t : BusCpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (p : Addr) (root : Mapped t) (rd : Read t.external.ram lin p 1) :
    (X86.Instructions.MOVZX_GPRv_MEMb_1 ip ctx mod reg rm).run s =
      let dst : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movzxSpec n ((Operand.mem p : Operand 8).read t)) next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with
          operand_size := 64, address_size := asz,
          lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalRead t ht seg addr lin hseg 8 (by decide) p root rd
    unfold X86.Instructions.MOVZX_GPRv_MEMb_1
    simp only [writeResult, Operand.write_reg64]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      liftM => movzx_operation_of_sizes _ 8 64 (by decide) (by decide) _,
      Write_GPR => writeGPR64_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]
  · have hcontext :
        {ctx with
          operand_size := 32, address_size := asz,
          lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalRead t ht seg addr lin hseg 8 (by decide) p root rd
    unfold X86.Instructions.MOVZX_GPRv_MEMb_1
    simp only [writeResult, Operand.write_reg32]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      liftM => movzx_operation_of_sizes _ 8 32 (by decide) (by decide) _,
      Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem mov_m_imm32_form [Bindings] {asz : Int} (s t u : BusCpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 32)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 32).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 4#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (hu : DataModel.DataReady u)
    (p : Addr) (root : Mapped u) (hw : Store u.external.ram lin p (n / 8)) :
    (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s =
      (.ok (), writeResult (dataAccess u "store") (.mem p : Operand n)
        (movSpec (imm.signExtend n)) (BitVec.add next 4#64)) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hwrite := logicalWrite (withNextIP u (BitVec.add next 4#64))
      (DataModel.dataReady_of_fixedPart hu rfl rfl) seg addr lin
      hseg 64
      (by decide) (imm.signExtend 64) p root hw
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 4#64 →
        Handle_RIP_Relative_Address asz isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hwrite := logicalWrite (withNextIP u (BitVec.add next 4#64))
      (DataModel.dataReady_of_fixedPart hu rfl rfl) seg addr lin
      hseg 32
      (by decide) (imm.signExtend 32) p root hw
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 4#64 →
        Handle_RIP_Relative_Address asz isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

theorem mov_r_m_form [Bindings] {asz : Int} (s t : BusCpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (p : Addr) (root : Mapped t) (rd : Read t.external.ram lin p (n / 8)) :
    (X86.Instructions.MOV_GPRv_MEMv_1 ip ctx mod reg rm).run s =
      let dst : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movSpec ((Operand.mem p : Operand n).read t)) next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalRead t ht seg addr lin hseg 64 (by decide) p root rd
    unfold X86.Instructions.MOV_GPRv_MEMv_1
    simp only [writeResult, Operand.write_reg64]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      Write_GPR => writeGPR64_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalRead t ht seg addr lin hseg 32 (by decide) p root rd
    unfold X86.Instructions.MOV_GPRv_MEMv_1
    simp only [writeResult, Operand.write_reg32]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem mov_m_r_form [Bindings] {asz : Int} (s t : BusCpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (ht : DataModel.DataReady t) (hmode : In64BitMode t)
    (p : Addr) (root : Mapped t) (hw : Store t.external.ram lin p (n / 8)) :
    (X86.Instructions.MOV_MEMv_GPRv_1 ip ctx mod reg rm).run s =
      let src : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "store") (.mem p : Operand n) (movSpec (src.read t))
        next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hwrite := logicalWrite (withNextIP t next)
      (DataModel.dataReady_of_fixedPart ht rfl rfl) seg addr lin hseg 64 (by decide)
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 64).read t) p root hw
    unfold X86.Instructions.MOV_MEMv_GPRv_1
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with (readGPR64_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hwrite := logicalWrite (withNextIP t next)
      (DataModel.dataReady_of_fixedPart ht rfl rfl) seg addr lin hseg 32 (by decide)
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 32).read t) p root hw
    unfold X86.Instructions.MOV_MEMv_GPRv_1
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

end Kernel.Proofs.Direct.HighCert
