import Harness.Proofs.ForkFields

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop

namespace Direct.ForkWord
open X86Proofs.CFG X86Proofs.Lift
variable {root : Word} {s : Cpu}

def Access (m : Uart.Bus) (va pa : Word) (n : Nat) :=
  (va = pa ∧ Backed m.ram pa n) ∨ (Span m va pa n ∧ pa.toNat % 8 = 0)

section
variable [b : Bindings]
theorem translateAccess (r : Active root s) (h : Enabled root s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hnum : l.num_bytes = count) (one : 0 < count ∧ count ≤ 8)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 0)
    {pa : Address} (lo : 2^32 ≤ pa.toNat) (hi : pa.toNat + count ≤ 2^38)
    (addr : l.linear_address = pa + directOffset) (aligned : pa.toNat % 8 = 0) :
    ∃ p, (Translate_Linear_To_Physical l access).run s = (.ok p, s) ∧
      IdentityAccess p pa count := by
  obtain ⟨tr,ht,res,_,wb⟩ := translate r h l access shadow cpl lo (by omega) addr
  have modulo : l.linear_address.toNat % 8 = 0 := by
    rw [addr,BitVec.toNat_add_of_lt (by change pa.toNat + 0xffff800000000000 < 2^64; omega),show directOffset.toNat = 0xffff800000000000 from rfl]; omega
  refine ⟨_,bus_translateLinearToPhysical_run s s l access tr r.cr0
    (isLinearAccessSplitAcross4KBPages_run_of_fits s _ _ r.cr0 (by omega) (by omega)) ht,
    ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega, fun hs => ?_, fun i => ?_,wb⟩⟩
  · cases hs
  · simp only [physicalByteAddress,singleTranslation,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte,res]
    rfl

theorem logicalRead (r : Active root s) (h : Enabled root s) (seg : Segment) (off va : Address)
    (access : SegAccess seg off va) {n : Nat}
    (hn : n = 64 ∨ n = 32)
    {pa : Address} (ok : Access s.external va pa (n/8)) :
    (Logical_Mem_Read seg off n .Memory_Read .Normal_Alignment false).run s =
      (.ok (memLoad s.external pa n), dataAccess s "load") := by
  rcases ok with ⟨rfl,low⟩ | ⟨ok,aligned⟩
  · letI := fetch root
    letI := data root
    exact logicalMemRead_run_seg s r seg off va access n (by omega) .Memory_Read (.inl rfl) low.limit low
  let t : Cpu :=  {s with oracle := oracleSkip s.oracle 464}
  have rt : Active root t := r.of_fixedPart rfl r.tables
  have ht : Enabled root t := h.keep rfl (fun _ _ => rfl)
  have hl := linear r seg off va access n (by omega) ok
  obtain ⟨p,tr,id⟩ := translateAccess rt ht (accessLinear s seg off va n)
    .Memory_Read (n/8) rfl (by omega) rfl r.kernel ok.lo ok.hi ok.address aligned
  have phys := physicalMemRead_run n (by omega) id t rt.smrr ok.present
  unfold Logical_Mem_Read
  rw [X86Proofs.accelerated_eq_self]
  unfold Logical_Mem_Read.source
  rcases hn with rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkReadPermission_run_of_mode _ _
      (in64BitMode_of_flatCode64 r.cpu.cs r.cpu.efer.lma))]
    refine (specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide))).trans ?_
    refine (specM_bind_run _ _ (show (get : X86.Runtime.SpecM X86.Exception Cpu Cpu).run t = (.ok t,t) from rfl)).trans ?_
    refine (specM_bind_run _ _ hl).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataReadBreakpoint_run t _ _ rt.cpu.debug)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

theorem logicalWrite (r : Active root s) (h : Enabled root s) (seg : Segment) (off va : Address)
    (access : SegAccess seg off va) {n : Nat}
    (hn : n = 64 ∨ n = 32)
    {pa : Address} (ok : Access s.external va pa (n/8)) (v : BitVec n) :
    (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.ok (), {dataAccess s "store" with external := memStore s.external pa v}) := by
  rcases ok with ⟨rfl,low⟩ | ⟨ok,aligned⟩
  · letI := fetch root
    letI := data root
    exact logicalMemWrite_run_seg s r seg off va access n (by omega) v low.limit low
  let t : Cpu := {s with oracle := oracleSkip s.oracle 464}
  have rt : Active root t := r.of_fixedPart rfl r.tables
  have ht : Enabled root t := h.keep rfl (fun _ _ => rfl)
  have hl := linear r seg off va access n (by omega) ok
  obtain ⟨p,tr,id⟩ := translateAccess rt ht (accessLinear s seg off va n)
    .Memory_Write (n/8) rfl (by omega) rfl r.kernel ok.lo ok.hi ok.address aligned
  letI := fetch root
  letI := data root
  have phys := physicalMemWrite_run n (by omega) id v t rt.smrr ok.present
  unfold Logical_Mem_Write
  rw [X86Proofs.accelerated_eq_self]
  unfold Logical_Mem_Write.source
  rcases hn with rfl | rfl <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkWritePermission_run_of_mode _ _
      (in64BitMode_of_flatCode64 r.cpu.cs r.cpu.efer.lma))]
    refine (specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide))).trans ?_
    refine (specM_bind_run _ _ (show (get : X86.Runtime.SpecM X86.Exception Cpu Cpu).run t = (.ok t,t) from rfl)).trans ?_
    refine (specM_bind_run _ _ hl).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ rt.cpu.debug)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

end

private theorem mov_r_m_form [Bindings] {pa : Address} {asz : Int} (s t : Cpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (r : Active root t) (f : Enabled root t) (hmode : In64BitMode t)
    (ok : Access t.external lin pa (n / 8)) :
    (X86.Instructions.MOV_GPRv_MEMv_1 ip ctx mod reg rm).run s =
      let dst : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movSpec ((Operand.mem pa : Operand n).read t)) next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hread := logicalRead (n := 64) r f seg addr lin hseg (by decide) ok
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
    have hread := logicalRead (n := 32) r f seg addr lin hseg (by decide) ok
    unfold X86.Instructions.MOV_GPRv_MEMv_1
    simp only [writeResult, Operand.write_reg32]
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

private theorem mov_m_r_form [Bindings] {pa : Address} {asz : Int} (s t : Cpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (r : Active root t) (f : Enabled root t) (hmode : In64BitMode t) (ok : Access t.external lin pa (n / 8)) :
    (X86.Instructions.MOV_MEMv_GPRv_1 ip ctx mod reg rm).run s =
      let src : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "store") (.mem pa : Operand n) (movSpec (src.read t))
        next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hwrite := logicalWrite (s := withNextIP t next) (n := 64)
      (r.of_fixedPart rfl r.tables) (f.keep rfl fun _ _ => rfl) seg addr lin hseg (by decide) ok
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 64).read t)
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
    have hwrite := logicalWrite (s := withNextIP t next) (n := 32)
      (r.of_fixedPart rfl r.tables) (f.keep rfl fun _ _ => rfl) seg addr lin hseg (by decide) ok
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 32).read t)
    unfold X86.Instructions.MOV_MEMv_GPRv_1
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

private theorem mov_m_imm32_form [Bindings] {pa : Address} {asz : Int} (s t u : Cpu)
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
    (r : Active root u) (f : Enabled root u) (ok : Access u.external lin pa (n / 8)) :
    (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s =
      (.ok (), writeResult (dataAccess u "store") (.mem pa : Operand n)
        (movSpec (imm.signExtend n)) (BitVec.add next 4#64)) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hwrite := logicalWrite (s := withNextIP u (BitVec.add next 4#64)) (n := 64)
      (r.of_fixedPart rfl r.tables) (f.keep rfl fun _ _ => rfl) seg addr lin hseg (by decide) ok
      (imm.signExtend 64)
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
    have hwrite := logicalWrite (s := withNextIP u (BitVec.add next 4#64)) (n := 32)
      (r.of_fixedPart rfl r.tables) (f.keep rfl fun _ _ => rfl) seg addr lin hseg (by decide) ok
      (imm.signExtend 32)
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 4#64 →
        Handle_RIP_Relative_Address asz isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

theorem mov_rex_8B_memory_step [Bindings] {pa : Address} (s : Cpu)
    (r : Active root s) (f : Enabled root s) (rex : UInt8)
    (hrex : RexPrefix rex.toBitVec) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (rexContext s.DS rex.toBitVec).operand_size = n) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : codeBytes root s (rex :: 0x8B :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32)
    (hread : Access s.external (am.addrAt s (3 + am.tail.length)) pa (n / 8)) :
    let dst : Operand n := .reg (gprNumber 0 (rexR rex.toBitVec) reg)
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movSpec ((Operand.mem pa : Operand n).read t))
        (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))))) := by
  letI := fetch root
  letI : MemoryLayout Uart.Bus := layout
  letI := data root
  have h : ReadyToStep s := r.toReady
  intro dst
  have hlow' : s.RIP.toNat + (rex :: 0x8B :: am.modrm reg :: am.tail).length ≤ memoryLimit Uart.Bus := by
    change _ ≤ 2^32
    simp only [List.length_cons]; omega
  have hdecode := decodeLegacy0_run_of_rex_8B_memory s h rex (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x8B :: am.modrm reg :: am.tail) :=
    hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j _ => getElem?_cons3 _ _ _ _ j) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show 4 + am.tail.length = 3 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (3 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have ht : Active root t := r.of_fixedPart rfl r.tables
  have ft : Enabled root t := f.keep rfl fun _ _ => rfl
  have hsegs := DataModel.modelReady_segments h.model am.isStack
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [haddr] at hrip
  rw [mov_r_m_form _ t _ _ _ _ _ n hn hsize rfl rfl _ _ _ _ _ hea hrip _
    (SegAccess.nullData _ hsegs.1 hsegs.2 _) ht ft hmode hread] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0x8B _ hrex (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem mov_rex_89_memory_step [Bindings] {pa : Address} (s : Cpu)
    (r : Active root s) (f : Enabled root s) (rex : UInt8)
    (hrex : RexPrefix rex.toBitVec) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (rexContext s.DS rex.toBitVec).operand_size = n) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : codeBytes root s (rex :: 0x89 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32)
    (hw : Access s.external (am.addrAt s (3 + am.tail.length)) pa (n / 8)) :
    let src : Operand n := .reg (gprNumber 0 (rexR rex.toBitVec) reg)
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (3 + am.tail.length) fun t =>
      writeResult (dataAccess t "store") (.mem pa : Operand n)
        (movSpec (src.read s)) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))))) := by
  letI := fetch root
  letI : MemoryLayout Uart.Bus := layout
  letI := data root
  have h : ReadyToStep s := r.toReady
  intro src
  have hlow' : s.RIP.toNat + (rex :: 0x89 :: am.modrm reg :: am.tail).length ≤ memoryLimit Uart.Bus := by
    change _ ≤ 2^32
    simp only [List.length_cons]; omega
  have hdecode := decodeLegacy0_run_of_pfx_89_memory s h rex (am.modrm reg) (rexContext s.DS rex.toBitVec) rfl
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x89 :: am.modrm reg :: am.tail) :=
    hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j _ => getElem?_cons3 _ _ _ _ j) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show 4 + am.tail.length = 3 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (3 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have ht : Active root t := r.of_fixedPart rfl r.tables
  have ft : Enabled root t := f.keep rfl fun _ _ => rfl
  have hsegs := DataModel.modelReady_segments h.model am.isStack
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [haddr] at hrip
  rw [mov_m_r_form _ t _ _ _ _ _ n hn hsize rfl rfl _ _ _ _ _ hea hrip _
    (SegAccess.nullData _ hsegs.1 hsegs.2 _) ht ft hmode hw] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0x89 _ hrex (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem mov_m64_imm32_step [Bindings] {pa : Address} (s : Cpu)
    (r : Active root s) (f : Enabled root s) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (hcode : codeBytes root s (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32)
    (hw : Access s.external (am.addrAt s (7 + am.tail.length)) pa 8) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (7 + am.tail.length) fun t =>
      writeResult (dataAccess t "store") (.mem pa : Operand 64)
        (movSpec (imm.signExtend 64)) (BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length))))) := by
  letI := fetch root
  letI : MemoryLayout Uart.Bus := layout
  letI := data root
  have h : ReadyToStep s := r.toReady
  have htl := am.tail_length_le
  have hlow' : s.RIP.toNat + (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)).length ≤
      memoryLimit Uart.Bus := by
    change _ ≤ 2^32
    simp only [List.length_cons, List.length_append, immBytes_length]; omega
  have hdecode := decodeLegacy0_run_of_pfx_C7_memory s h rex (am.modrm 0) (rexContext s.DS rex.toBitVec) rfl
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (by rw [AddrMode.modrmReg_modrm]) _ hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) := hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j hj => getElem?_cons3_append _ _ _ _ _ j hj) (by simp; omega) (by omega)
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (4 + am.tail.length)) := hea
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) (4 + am.tail.length) h.fetchReady hc hlow' 32
    (by decide) imm (3 + am.tail.length)
    (fun j hj => by
      have := immBytes_getElem?_append (rex :: 0xC7 :: am.modrm 0 :: am.tail) imm j hj
      simp only [List.length_cons, List.cons_append] at this
      rwa [show am.tail.length + 1 + 1 + 1 + j = 3 + am.tail.length + j by omega] at this)
    (by simp; omega) (by omega)
  rw [show 4 + am.tail.length + 32 / 8 = 7 + am.tail.length + 1 by omega] at himm
  let u := afterFetches (beforeFetch s) (7 + am.tail.length + 1)
  have ht : Active root u := r.of_fixedPart rfl r.tables
  have ft : Enabled root u := f.keep rfl fun _ _ => rfl
  have hsegs := DataModel.modelReady_segments h.model am.isStack
  have hmode : In64BitMode u := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hend : BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64 =
      BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length)) := by
    have := add_ofNat_add s.RIP (3 + am.tail.length) 4
    rw [show 3 + am.tail.length + 4 = 7 + am.tail.length by omega] at this
    exact this
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64)
  rw [show am.addr (beforeFetch s) _ = am.addrAt s (7 + am.tail.length) by
    rw [hend]; exact AddrMode.addr_of_gpr rfl _] at hrip
  rw [mov_m_imm32_form _ _ u _ _ _ _ 64 (.inl rfl) (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ imm
    hea himm hrip _ (SegAccess.nullData _ hsegs.1 hsegs.2 _) ht ft hw, hend] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xC7 _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end Direct.ForkWord
end JobChannel.HTTPS.Agent.Low
