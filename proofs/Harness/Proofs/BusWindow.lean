import Harness.Proofs.BusTranslate
import Harness.Proofs.BusCanonical

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable [b : Bindings] {root : BitVec 64} {s t : Cpu}

abbrev ceiling := 2^30

omit b in
theorem alignment (s : Cpu) (hcr0 : Prelude.SupportedIntegerCR0 s.CR0) :
    Is_Alignment_Checking_Enabled.run s = (.ok false, s) := by
  simp [Is_Alignment_Checking_Enabled, X86.CR0.AM, X86.RFLAGS.AC, get, getThe, liftM, bind,
    ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, MonadStateOf.get,
    monadLift, MonadLift.monadLift, pure, ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift,
    Functor.map, StateT.map, Bind.bind, x86_runtime, HAnd.hAnd, AndOp.and, strictAnd,
    (supportedIntegerCR0_extractLsb_am hcr0)]

structure Active [b : Bindings] (root : BitVec 64)
    (s : Cpu) : Prop where
  cpu : CpuReady s
  running : Prelude.ExecutionReady s
  decoder : DecoderFeatures s
  kernel : s.CPL = 0
  rpl : X86.Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) = 0
  csCode : s.CS.is_code.isSome
  csData : s.CS.is_64bit_mode_data_segment.isSome
  stack : s.SS.is_stack = some true
  ssCode : s.SS.is_code.isSome
  ssData : s.SS.is_64bit_mode_data_segment.isSome
  dsCode : s.DS.is_code.isSome
  dsData : s.DS.is_64bit_mode_data_segment.isSome
  cr3eq : s.CR3 = root
  kernelRoot : root = c6iMetalLayout.kernelPml4 ∨ ∃ i, root = c6iMetalLayout.slotPml4 i
  aligned : root.toNat % 4096 = 0
  rootBound : root.toNat < 2 ^ 48
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  pks : s.CR4.PKS = 0
  maxPA : 32 ≤ b.processor.config.Max_Physical_Address ∧
    b.processor.config.Max_Physical_Address ≤ 52
  smrr : Prelude.SMRRUnblocked b s
  memoryType : Prelude.WriteBackMemoryType b s 0
  lam : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_LAM_Encoding bit
  lass : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_LASS_Encoding bit
  lamSup : s.CR4.extractLsb' 28 1 = 0
  lassOff : s.CR4.extractLsb' 27 1 = 0
  tables : LowTables (TableBytes c6iMetalLayout) root ceiling s.external.ram

theorem Active.of_fixedPart (h : Active root s)
    (f : fixedPart t = fixedPart s) (tables : LowTables (TableBytes c6iMetalLayout) root ceiling t.external.ram) :
    Active root t := by
  have c := SameControls.of_fixedPart f
  have cs : t.CS = s.CS := congrArg (·.CS) f
  have ss : t.SS = s.SS := congrArg (·.SS) f
  have ds : t.DS = s.DS := congrArg (·.DS) f
  have ef : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) f
  have dr : t.DR7 = s.DR7 := congrArg (·.DR7) f
  have ae : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) f
  exact {
    cpu := ⟨cs ▸ h.cpu.cs, ef ▸ h.cpu.efer, c.cr4 ▸ h.cpu.cr4, dr ▸ h.cpu.debug, ae ▸ h.cpu.aet⟩
    running := executionReady_of_fixedPart h.running f
    decoder := h.decoder.of_sameControls c
    kernel := (congrArg (·.CPL) f).trans h.kernel
    rpl := cs ▸ h.rpl
    csCode := cs ▸ h.csCode
    csData := cs ▸ h.csData
    stack := ss ▸ h.stack
    ssCode := ss ▸ h.ssCode
    ssData := ss ▸ h.ssData
    dsCode := ds ▸ h.dsCode
    dsData := ds ▸ h.dsData
    cr3eq := (congrArg (·.CR3) f).trans h.cr3eq
    kernelRoot := h.kernelRoot
    aligned := h.aligned
    rootBound := h.rootBound
    cr0 := c.cr0 ▸ h.cr0
    cr4 := c.cr4 ▸ h.cr4
    pks := c.cr4 ▸ h.pks
    maxPA := h.maxPA
    smrr := smrrUnblocked_of_sameControls c h.smrr
    memoryType := writeBackMemoryType_of_sameControls c h.memoryType
    lam := h.lam.imp fun _ => reportsCPUFeature_of_sameControls c
    lass := h.lass.imp fun _ => reportsCPUFeature_of_sameControls c
    lamSup := c.cr4 ▸ h.lamSup
    lassOff := c.cr4 ▸ h.lassOff
    tables := tables }

theorem Active.tableBytes_low (_h : Active root s) (x : BitVec 64)
    (hx : TableBytes c6iMetalLayout x) : x.toNat < 2 ^ 32 := by
  have : c6iMetalLayout.pageTables.base.toNat + c6iMetalLayout.pageTables.size ≤ 2 ^ 32 := by decide
  obtain ⟨-, hi⟩ := hx
  omega

theorem Active.highClear (h : Active root s) {ram : Ram}
    {va : BitVec 64} {p : Path} (hp : LowPath (TableBytes c6iMetalLayout) ram root va p)
    (hva : va.toNat < ceiling) : HighClear p :=
  have : ceiling ≤ 2 ^ 32 := by decide
  highClear_of_walk h.tableBytes_low hp.frozen hp.resolves (by omega)

theorem Active.cr3Lam (h : Active root s) :
    s.CR3.extractLsb' 61 1 = 0 ∧ s.CR3.extractLsb' 62 1 = 0 := by
  rw [h.cr3eq]
  have hb := h.rootBound
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;>
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by decide)))] <;>
    rfl

omit b in
theorem table (m : Uart.Bus) (x : BitVec 64) (hx : TableBytes c6iMetalLayout x) :
    (visible m)[x]? = m.ram[x]? := by
  rw [← bus_read]
  have lt : x.toNat < 0x1a00000 + 0x20000000 := hx.2
  have ne : x ≠ Uart.page.base + 5 := by
    intro eq
    rw [eq] at lt
    exact (by decide : ¬ (Uart.page.base + 5).toNat < 0x1a00000 + 0x20000000) lt
  simp only [PhysicalMemory.read,beq_iff_eq,ne,ite_false]

theorem Active.setLAMCanonical (h : Active root s) (x : BitVec 64) :
    (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception Cpu (BitVec 64)) s = (.ok x, s) :=
  bus_wideSetLAMCanonical_id s x h.lamSup h.cr3Lam.1 h.cr3Lam.2

theorem Active.canonical (h : Active root s) (address : BitVec 64)
    (count : Nat) (haddr : address.toNat < 2 ^ 32) (hbound : address.toNat + count ≤ 2 ^ 32)
    (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) :=
  bus_wideCanonicalLow s address count h.cr0 h.cr4 h.cpu.efer.lme h.lam h.setLAMCanonical haddr hbound
    ignoreLAM

theorem Active.checkLASS (h : Active root s) (lin : Address_Translation) :
    (Check_LASS_Violation lin).run s = (.ok (), s) :=
  bus_wideCheckLASS s lin h.lass h.lassOff

theorem Active.translate (h : Active root s) (l : Address_Translation)
    (access : Memory_Access_Type) (shadow : l.is_shadow_stack_access = false)
    (cpl : l.translation_cpl = 0) (lo : 4096 ≤ l.linear_address.toNat)
    (hi : l.linear_address.toNat < ceiling) :
    ∃ tr, (Translate l access).run s = (.ok tr, s) ∧ tr.physical_address = l.linear_address ∧
      tr.size_in_bytes = l.num_bytes ∧ tr.memory_type = .Memory_Type_Write_Back := by
  obtain ⟨p, hp⟩ := h.tables _ lo hi
  have limit : ceiling ≤ 2^32 := by decide
  have typed : (Get_Memory_Type (physical p.pte l.linear_address)
      (p.translation l).page_pat_pcd_pwt).run s = (.ok .Memory_Type_Write_Back, s) := by
    rw [hp.pat l, hp.resolves]
    exact bus_getMemoryType_run s h.memoryType _ (by omega)
  have installed := hp.of_agree (table s.external)
  have rootEq : s.CR3 = root := h.cr3eq
  have ram : p.InRam (visible s.external) s.CR3 l.linear_address := by
    rw [rootEq]
    exact installed.entries
  exact ⟨_, bus_wideTranslateHigh s l access p ram hp.valid (h.highClear hp hi)
    h.smrr h.cr4 h.pks h.maxPA h.decoder.cetSS shadow h.cpu.efer.lme cpl (hp.supervisor l)
    (fun _ => hp.writable l) _ typed, hp.resolves, rfl, rfl⟩

theorem Active.translateAccess (h : Active root s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hnum : l.num_bytes = count) (hpos : 0 < count)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 0)
    (lo : 4096 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat + count ≤ ceiling) :
    ∃ p, (Translate_Linear_To_Physical l access).run s = (.ok p, s) ∧
      IdentityAccess p l.linear_address count := by
  have limit : ceiling ≤ 2^32 := by decide
  by_cases cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes
  · have e2 : (secondPageAccess l).linear_address.toNat =
        l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096) := by
      change (l.linear_address.toNat + (BitVec.ofInt 64
        (pageHeadBytes l.linear_address)).toNat) % 2 ^ 64 = _
      rw [pageHeadBytes_eq, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      omega
    obtain ⟨tr1, h1, pa1, sz1, wb1⟩ := h.translate (firstPageAccess l) access shadow cpl lo
      (show l.linear_address.toNat < ceiling by omega)
    obtain ⟨tr2, h2, pa2, -, -⟩ := h.translate (secondPageAccess l) access shadow cpl
      (by rw [e2]; omega) (by rw [e2]; omega)
    refine ⟨_, bus_translateLinearToPhysical_run_of_split s s s l access tr1 tr2 h.cr0
      (isLinearAccessSplitAcross4KBPages_run_of_crosses s _ _ h.cr0 (by omega) cross) h1 h2,
      ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega, fun _ => ?_, fun i => ?_, wb1⟩⟩
    · show 0 < tr1.size_in_bytes ∧ tr1.size_in_bytes < (count : Int)
      rw [sz1]
      show 0 < pageHeadBytes l.linear_address ∧ pageHeadBytes l.linear_address < (count : Int)
      rw [pageHeadBytes_eq]
      omega
    · obtain ⟨a, ha⟩ : ∃ a : BitVec 64, l.linear_address = a := ⟨_, rfl⟩
      have sz : tr1.size_in_bytes = ((4096 - a.toNat % 4096 : Nat) : Int) :=
        ha ▸ sz1.trans (pageHeadBytes_eq _)
      have pa1' : tr1.physical_address = a := pa1.trans ha
      have pa2' : tr2.physical_address = a + BitVec.ofNat 64 (4096 - a.toNat % 4096) := by
        rw [pa2]
        show BitVec.add l.linear_address (BitVec.ofInt 64 (pageHeadBytes l.linear_address)) = _
        rw [ha, pageHeadBytes_eq, BitVec.ofInt_natCast]
        rfl
      rw [ha]
      simp only [physicalByteAddress, splitTranslation, Bool.true_and, sz, Int.toNat_natCast,
        pa2', pa1']
      split
      · rename_i hge
        have hge : 4096 - a.toNat % 4096 ≤ i := by simpa using hge
        change a + BitVec.ofNat 64 (4096 - a.toNat % 4096) +
          BitVec.ofNat 64 (i - (4096 - a.toNat % 4096)) = _
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_cancel' hge]
      · rfl
  · obtain ⟨tr, ht, pa, -, wb⟩ := h.translate l access shadow cpl lo (by omega)
    refine ⟨_, bus_translateLinearToPhysical_run s s l access tr h.cr0
      (isLinearAccessSplitAcross4KBPages_run_of_fits s _ _ h.cr0 (by omega) (by omega)) ht,
      ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega, fun hs => ?_, fun i => ?_, wb⟩⟩
    · cases hs
    · simp only [physicalByteAddress, singleTranslation, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, pa]
      rfl

open Harness.Proofs.KernelSupport.TrapsPio in
theorem Active.fetchByte (h : Active root s) (k : Nat)
    (ip : BitVec 64) (byte : UInt8) (lo : 4096 ≤ ip.toNat) (hi : ip.toNat < ceiling)
    (stored : PhysicalMemory.read s.external ip = some byte) :
    ∃ logical linear physical,
      (Create_Logical_Address (nullDataSegment s.CS) ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k + 1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run
          (afterFetches s (k + 1)) = (.ok linear, afterFetches s (k + 1)) ∧
      (Translate_Linear_To_Physical linear .Memory_Execute).run (afterFetches s (k + 1)) =
        (.ok physical, afterFetches s (k + 1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k + 1)) =
        (.ok byte.toBitVec, afterFetches s (k + 1)) := by
  have limit : ceiling ≤ 2^32 := by decide
  let u := afterFetches s k
  let v : Cpu := {u with oracle := oracleSkip u.oracle 464}
  have hv : v = afterFetches s (k + 1) := by
    simp only [v, u, afterFetches, oracleSkip_oracleSkip, Nat.mul_succ]
  rw [← hv]
  have fixed : fixedPart v = fixedPart s := by
    simp only [v, u, fixedPart, beforeFetch, resetStepFields, afterFetches]
  have hv' : Active root v := h.of_fixedPart fixed h.tables
  let log : Address_Translation :=
    {(logicalAddressFromOracle u.oracle (nullDataSegment s.CS) u.CPL ip).1 with
      num_bytes := (1 : Int)}
  let lin : Address_Translation :=
    {log with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have can := hv'.canonical ip 1 (by omega) (by omega) true
  have hl := translateLogicalToLinear_run_of_checks v log ip h.cpu.cs h.cpu.efer.lma
    (computeLinearAddress_nullDataSegment_flat v s.CS ip h.cpu.cs h.cpu.efer.lma h.csData)
    (isSystemSegment_nullDataSegment s.CS) h.csCode true
    (isNullSegmentSelector_nullDataSegment s.CS)
    (alignment v hv'.cr0) (fun l => hv'.checkLASS l)
    can .Normal_Alignment (by show (0 : Int) < 1; decide) (AlignmentOk.normal _ _)
  obtain ⟨tr, ht, pa, -, -⟩ := hv'.translate lin .Memory_Execute rfl h.kernel lo hi
  have fits := isLinearAccessSplitAcross4KBPages_run_of_fits v ip 1 hv'.cr0 (by decide)
    (by have := Int.emod_lt (ip.toNat : Int) (by decide : (4096 : Int) ≠ 0); omega)
  have phys := bus_translateLinearToPhysical_run v v lin .Memory_Execute _ hv'.cr0 fits ht
  exact ⟨log, lin, _, createLogicalAddress_run u _ ip 8 (by decide), hl, phys,
    bus_physicalMemFetch_run _ v hv'.smrr byte (by
      rw [show (singleTranslation lin tr).translation1.physical_address = ip from pa]
      exact stored)⟩

end JobChannel.HTTPS.Agent.Low
