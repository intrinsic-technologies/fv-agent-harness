import Harness.Proofs.WideMap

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
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

namespace Direct

structure Span (m : Uart.Bus) (va pa : Address) (len : Nat) : Prop where
  address : va = pa + directOffset
  lo : 2^32 ≤ pa.toNat
  hi : pa.toNat + len ≤ 2^38
  present : ∀ i < len, (PhysicalMemory.read m (pa + BitVec.ofNat 64 i)).isSome

theorem Span.canonical {m va pa count} (h : Span m va pa count) (pos : 0 < count) :
    Canonical48 va ∧ Canonical48 (va + BitVec.ofNat 64 count - 1#64) := by
  have lim := h.hi
  have a : va.toNat = pa.toNat + 0xffff800000000000 := by
    rw [h.address]
    exact BitVec.toNat_add_of_lt (by change pa.toNat + 0xffff800000000000 < 2 ^ 64; omega)
  refine ⟨.inr (by omega), .inr ?_⟩
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable [b : Bindings] {s : Cpu}

theorem linear (r : Active root s) (seg : Segment) (off va : Address)
    (access : SegAccess seg off va) (n : Nat) (hpos : 0 < n / 8)
    {pa : Address} (ok : Span s.external va pa (n/8)) :
    let t : Cpu := {s with oracle := oracleSkip s.oracle 464}
    let logical := {(logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n/8 : Nat)}
    (Translate_Logical_To_Linear logical .Normal_Alignment t.CS false).run t =
      (.ok (accessLinear s seg off va n), t) := by
  intro t logical
  have rt : Active root t := r.of_fixedPart rfl r.tables
  obtain ⟨first,last⟩ := ok.canonical hpos
  obtain ⟨flag, null⟩ := access.null
  exact translateLogicalToLinear_run_of_checks t logical va r.cpu.cs r.cpu.efer.lma
    (access.linear t t.CS r.cpu.cs r.cpu.efer.lma) access.system access.code flag null
    (alignment t r.cr0) rt.checkLASS
    (bus_wideCanonicalData t va (n/8) r.cr0.pg r.cr4.pae r.cr4.la57 r.cpu.efer.lme rt.lam
      rt.setLAMCanonical hpos (canonical48_run first) (canonical48_run last) false)
    .Normal_Alignment (by change (0 : Int) < ((n/8 : Nat) : Int); omega)
    (by change AlignmentOk .Normal_Alignment va ((n / 8 : Nat) : Int).toNat
        rw [Int.toNat_natCast]; exact AlignmentOk.normal _ _)

theorem translateAccess (r : Active root s) (h : Enabled root s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hnum : l.num_bytes = count) (one : count = 1)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 0)
    {pa : Address} (lo : 2^32 ≤ pa.toNat) (hi : pa.toNat + count ≤ 2^38)
    (addr : l.linear_address = pa + directOffset) :
    ∃ p, (Translate_Linear_To_Physical l access).run s = (.ok p, s) ∧
      IdentityAccess p pa count := by
  obtain ⟨tr,ht,res,_,wb⟩ := translate r h l access shadow cpl lo (by omega) addr
  refine ⟨_,bus_translateLinearToPhysical_run s s l access tr r.cr0
    (isLinearAccessSplitAcross4KBPages_run_of_fits s _ _ r.cr0 (by omega) (by omega)) ht,
    ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega, fun hs => ?_, fun i => ?_,wb⟩⟩
  · cases hs
  · simp only [physicalByteAddress,singleTranslation,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte,res]
    rfl

theorem logicalRead (r : Active root s) (h : Enabled root s) (seg : Segment) (off va : Address)
    (access : SegAccess seg off va) {n : Nat}
    (hn : n = 8)
    {pa : Address} (ok : Span s.external va pa (n/8)) :
    (Logical_Mem_Read seg off n .Memory_Read .Normal_Alignment false).run s =
      (.ok (memLoad s.external pa n), dataAccess s "load") := by
  let t : Cpu := {s with oracle := oracleSkip s.oracle 464}
  have rt : Active root t := r.of_fixedPart rfl r.tables
  have ht : Enabled root t := h.keep rfl (fun _ _ => rfl)
  have hl := linear r seg off va access n (by omega) ok
  obtain ⟨p,tr,id⟩ := translateAccess rt ht (accessLinear s seg off va n)
    .Memory_Read (n/8) rfl (by omega) rfl r.kernel ok.lo ok.hi ok.address
  have phys := physicalMemRead_run n (by omega) id t rt.smrr ok.present
  unfold Logical_Mem_Read
  rw [X86Proofs.accelerated_eq_self]
  unfold Logical_Mem_Read.source
  subst n <;>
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
    (hn : n = 8)
    {pa : Address} (ok : Span s.external va pa (n/8)) (v : BitVec n) :
    (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.ok (), {dataAccess s "store" with external := memStore s.external pa v}) := by
  let t : Cpu := {s with oracle := oracleSkip s.oracle 464}
  have rt : Active root t := r.of_fixedPart rfl r.tables
  have ht : Enabled root t := h.keep rfl (fun _ _ => rfl)
  have hl := linear r seg off va access n (by omega) ok
  obtain ⟨p,tr,id⟩ := translateAccess rt ht (accessLinear s seg off va n)
    .Memory_Write (n/8) rfl (by omega) rfl r.kernel ok.lo ok.hi ok.address
  letI := fetch root
  letI := data root
  have phys := physicalMemWrite_run n (by omega) id v t rt.smrr ok.present
  unfold Logical_Mem_Write
  rw [X86Proofs.accelerated_eq_self]
  unfold Logical_Mem_Write.source
  subst n <;>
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

end Direct
end JobChannel.HTTPS.Agent.Low
