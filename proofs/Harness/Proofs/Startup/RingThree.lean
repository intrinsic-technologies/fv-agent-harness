import Harness.Proofs.Startup.Sites
import Harness.Proofs.Startup.Width

set_option autoImplicit false
namespace JobChannel.Startup.RingThree
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging

def UserPath (p : Path) : Prop :=
  Level_5_Or_4_Paging_PML4E_Type.US p.pml4e = 1 ∧
  Level_5_Or_4_Paging_PDPTE_PD_Type.US p.pdpte = 1 ∧
  Level_5_Or_4_Paging_PDE_Type.US p.pde = 1 ∧
  Level_5_Or_4_Paging_PTE_Type.US p.pte = 1

theorem user_permission {p : Path} (r : UserPath p) (l : Address_Translation) :
    (p.translation l).is_user_mode_address = true := by
  obtain ⟨l4,l3,l2,l1⟩ := r
  simp [Path.translation,l4,l3,l2,l1]
  rfl

def UserBacked [Bindings] (a : AddressSpace) (ram : Ram) : Prop :=
  ∀ va pa, a.vaToPa va = some pa → ∃ p, Mapping a ram va pa p ∧ UserPath p ∧ Addressable p physicalBits

structure Controls [b : Bindings] (a : AddressSpace) (s : RamState) : Prop where
  cpu : CpuReady s
  running : Prelude.ExecutionReady s
  decoder : DecoderFeatures s
  user : s.CPL = 3
  root : s.CR3 = a.cr3
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  pks : s.CR4.PKS = 0
  lme : s.IA32_EFER.LME = 1
  maxPA : 32 ≤ b.processor.config.Max_Physical_Address ∧
    b.processor.config.Max_Physical_Address ≤ 52
  smrr : Prelude.SMRRUnblocked b s

structure UserReady [Bindings] (a : AddressSpace) (s : RamState) : Prop extends Controls a s where
  backed : UserBacked a s.external

theorem UserReady.of_fixedPart [Bindings] {a s t} (r : UserReady a s)
    (f : fixedPart t = fixedPart s) (backed : UserBacked a t.external) : UserReady a t := by
  have c := SameControls.of_fixedPart f
  have cs : t.CS = s.CS := congrArg (·.CS) f
  have ef : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) f
  have dr : t.DR7 = s.DR7 := congrArg (·.DR7) f
  have ae : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) f
  exact ⟨⟨⟨cs ▸ r.cpu.cs, ef ▸ r.cpu.efer, c.cr4 ▸ r.cpu.cr4, dr ▸ r.cpu.debug,
    ae ▸ r.cpu.aet⟩, executionReady_of_fixedPart r.running f, r.decoder.of_sameControls c,
    (congrArg (·.CPL) f).trans r.user, (congrArg (·.CR3) f).trans r.root,
    c.cr0 ▸ r.cr0, c.cr4 ▸ r.cr4, c.cr4 ▸ r.pks, ef ▸ r.lme, r.maxPA,
    smrrUnblocked_of_sameControls c r.smrr⟩, backed⟩

open Harness.Proofs.KernelSupport.TrapsPio in
theorem user_fetch_stages [Bindings] {a : AddressSpace} (s : RamState) (r : UserReady a s)
    (env : FetchConditions a s) (k : Nat) {ip pa : Address} (mapped : a.vaToPa ip = some pa)
    {byte : UInt8} (stored : s.external[pa]? = some byte) :
    ∃ logical linear ph,
      (Create_Logical_Address (nullDataSegment s.CS) ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k+1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run (afterFetches s (k+1)) =
        (.ok linear, afterFetches s (k+1)) ∧
      (Translate_Linear_To_Physical linear .Memory_Execute).run (afterFetches s (k+1)) =
        (.ok ph, afterFetches s (k+1)) ∧ ph.translation1.physical_address = pa ∧
      (Physical_Mem_Fetch ph).run (afterFetches s (k+1)) = (.ok byte.toBitVec, afterFetches s (k+1)) := by
  let u := afterFetches s k
  let v : RamState := {u with oracle := oracleSkip u.oracle 464}
  have hv : v = afterFetches s (k+1) := by
    simp only [v, u, afterFetches, oracleSkip_oracleSkip, Nat.mul_succ]
  rw [← hv]
  have fixed : fixedPart v = fixedPart s := by
    simp only [v, u, fixedPart, beforeFetch, resetStepFields, afterFetches]
  have r' := r.of_fixedPart fixed r.backed
  have e' := env.of_fixedPart fixed
  obtain ⟨p, m, user, fitsPA⟩ := r'.backed ip pa mapped
  let log := {(logicalAddressFromOracle u.oracle (nullDataSegment s.CS) u.CPL ip).1 with
    num_bytes := (1 : Int)}
  let lin := {log with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have hc := canonical48_run m.canonical
  have can := isCanonicalWrtPagingMode_run_of_position v ip 1 r.cr0.pg r.cr4.pae r.cr4.la57
    r.lme (cpuidLAM_run v e'.lam) (by decide) hc (by simpa only [BitVec.add_sub_cancel] using hc) true
  have hl := translateLogicalToLinear_run_of_checks v log ip r.cpu.cs r.cpu.efer.lma
    (computeLinearAddress_nullDataSegment_flat v s.CS ip r.cpu.cs r.cpu.efer.lma env.dataFlag)
    (isSystemSegment_nullDataSegment s.CS) env.codeFlag true (isNullSegmentSelector_nullDataSegment s.CS)
    (isAlignmentCheckingEnabled_run v r.cr0) (fun l => checkLASSViolation_run v l e'.lass)
    can .Normal_Alignment (by show (0 : Int) < 1; decide) (AlignmentOk.normal _ _)
  obtain ⟨mt, hmt⟩ := e'.typed ip pa mapped (p.translation lin).page_pat_pcd_pwt
  have tr := translate_user v lin p (r'.root ▸ m.entries)
    m.valid fitsPA r'.smrr r'.cr4 r'.pks r'.maxPA r'.decoder.cetSS rfl r'.lme r'.user
    rfl (user_permission user lin) .Memory_Execute (by simp) mt (m.resolves ▸ hmt)
  have fits := isLinearAccessSplitAcross4KBPages_run_of_fits v ip 1 r.cr0 (by decide)
    (by have := Int.emod_lt (ip.toNat : Int) (by decide : (4096 : Int) ≠ 0); omega)
  have phys := translateLinearToPhysical_run v v lin .Memory_Execute _ r.cr0 fits tr
  exact ⟨log, lin, _, createLogicalAddress_run u _ ip 8 (by decide), hl, phys, m.resolves,
    physicalMemFetch_run _ v r.smrr byte (by
      change s.external[physical p.pte ip]? = _
      rw [m.resolves]; exact stored)⟩

@[instance_reducible] def userFetchModel [Bindings] (a : AddressSpace) : MemoryModel Ram where
  toMemoryLayout := fetchLayout a
  ModelReady s := UserReady a s ∧ FetchConditions a s
  FetchReady s := UserReady a s ∧ FetchConditions a s
  modelReady_of_fixedPart h f mem := ⟨h.1.of_fixedPart f (mem ▸ h.1.backed), h.2.of_fixedPart f⟩
  modelReady_fetchReady h := ⟨h.1.of_fixedPart rfl h.1.backed, h.2.of_fixedPart rfl⟩
  fetchReady_afterFetches h _ := ⟨h.1.of_fixedPart rfl h.1.backed, h.2.of_fixedPart rfl⟩
  fetchReady_cs h := h.1.cpu.cs
  fetchReady_lma h := h.1.cpu.efer.lma
  fetchReady_cr0 h := h.1.cr0.toProtectedModePaging
  fetchSegment _ := ⟨_, rfl⟩
  fetchByte s k ip byte h _ hm seg hs := by
    have eq : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    obtain ⟨pa, mapped, stored⟩ := hm
    obtain ⟨l, v, p, h₁, h₂, h₃, _, h₄⟩ := user_fetch_stages s h.1 h.2 k mapped stored
    exact ⟨l, v, p, h₁, h₂, h₃, h₄⟩

end JobChannel.Startup.RingThree
