import Kernel.Proofs.NicBarBacking
import Kernel.Proofs.UcAccessLogical
import X86Proofs.Instructions.Mov.Operation

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Word (a : Addr) : Prop where
  lo : 0xa8000000 ≤ a.toNat
  hi : a.toNat + 4 ≤ 0xa8002000
  fit : a.toNat % 4096 + 4 ≤ 4096

structure Access (root : Addr) (m : Ram) (a : Addr) : Prop where
  cr3 : root = 0x1a00000
  boot : BootPT.Ready m
  slots : UcWalk.Slots m
  mem : Backed m
  word : Word a

theorem Access.write [inst : Bindings] (s : BusCpu) (ready : Core inst s)
    {seg : Segment} {a lin : Addr} (hs : SegAccess seg a lin) (v : BitVec 32)
    (hw : Access s.CR3 s.external.ram lin) :
    (Logical_Mem_Write (size := 32) seg a v .Normal_Alignment false false
      .Memory_Type_Unknown false).run s =
      (.ok (), (Operand.mem lin : Operand 32).write (dataAccess s "store") v) :=
  UcWalk.logical_write (n := 32) ⟨.inl ⟨hw.word.lo,hw.word.hi⟩,hw.word.fit⟩
    ready hw.cr3 hw.boot hw.slots hs (.inr (.inr (.inl rfl))) v
    (hw.mem.word hw.word.lo hw.word.hi) .Normal_Alignment (AlignmentOk.normal _ _)

theorem registerForm [inst : Bindings] {asz : Int} (s t : BusCpu)
    (ip : Addr) (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 32) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : Addr) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : Addr) (hseg : SegAccess seg addr lin)
    (ht : Core inst t) (hmode : In64BitMode t) (hw : Access t.CR3 t.external.ram lin) :
    (X86.Instructions.MOV_MEMv_GPRv_1 ip ctx mod reg rm).run s =
      let src : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "store") (.mem lin : Operand 32) (movSpec (src.read t))
        next) := by
  have hcontext :
      {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hwrite := Access.write (withNextIP t next) (ht.transfer_eq rfl rfl) hseg
    ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 32).read t) hw
  unfold X86.Instructions.MOV_MEMv_GPRv_1
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with (readGPR32_run _ _ hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

theorem immediateForm [inst : Bindings] {asz : Int} (s t u : BusCpu)
    (ip : Addr) (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 32) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : Addr) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 32)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 32).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 4#64) = .ok addr)
    (lin : Addr) (hseg : SegAccess seg addr lin)
    (hu : Core inst u) (hw : Access u.CR3 u.external.ram lin) :
    (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s =
      (.ok (), writeResult (dataAccess u "store") (.mem lin : Operand 32)
        (movSpec (imm.signExtend 32)) (BitVec.add next 4#64)) := by
  have hcontext :
      {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hwrite := Access.write (withNextIP u (BitVec.add next 4#64))
    (hu.transfer_eq rfl rfl) hseg (imm.signExtend 32) hw
  unfold X86.Instructions.MOV_MEMv_IMMz_1
  have hrip' : ∀ x, x = BitVec.add next 4#64 →
      Handle_RIP_Relative_Address asz isRip off x = .ok addr := fun _ h => h ▸ hrip
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with hfetch
  iterate 3 spec_bind_rfl
  refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

end Kernel.Proofs.Direct.NicBar
