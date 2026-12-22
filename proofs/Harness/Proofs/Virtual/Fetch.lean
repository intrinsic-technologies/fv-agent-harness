import Harness.Proofs.Virtual.Checks

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

variable [b : Bindings] {s : Cpu a live}

open Harness.Proofs.KernelSupport.TrapsPio in
theorem Ok.fetch (h : Ok s) (k : Nat) {ip : Address} {byte : UInt8}
    (below : ip.toNat < ceiling) (stored : PhysicalMemory.read s.external ip = some byte) :
    ∃ logical linear physical,
      (Create_Logical_Address (nullDataSegment s.CS) ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k+1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run (afterFetches s (k+1)) =
        (.ok linear, afterFetches s (k+1)) ∧
      (Translate_Linear_To_Physical.interpreted linear .Memory_Execute).run
          (afterFetches s (k+1)) = (.ok physical, afterFetches s (k+1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k+1)) =
        (.ok byte.toBitVec, afterFetches s (k+1)) := by
  let u := afterFetches s k
  let v : Cpu a live := {u with oracle := oracleSkip u.oracle 464}
  have hv : v = afterFetches s (k+1) := by
    simp only [v,u,afterFetches,oracleSkip_oracleSkip,Nat.mul_succ]
  rw [← hv]
  have r : Ok v := h.other rfl rfl
  have ctl := h.window.ctl
  let log := {(logicalAddressFromOracle u.oracle (nullDataSegment s.CS) u.CPL ip).1 with
    num_bytes := (1 : Int)}
  let lin := {log with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have can := r.canonical ip 1 (by decide) below true
  have hl := translateLogicalToLinear_run_of_checks v log ip ctl.cpu.cs ctl.cpu.efer.lma
    (computeLinearAddress_nullDataSegment_flat v s.CS ip ctl.cpu.cs ctl.cpu.efer.lma h.fetchOk.dataFlag)
    (isSystemSegment_nullDataSegment s.CS) h.fetchOk.codeFlag true (isNullSegmentSelector_nullDataSegment s.CS)
    r.align_ok r.lass_ok can .Normal_Alignment (by show (0 : Int) < 1; decide)
    (AlignmentOk.normal _ _)
  have sp : Span live ip.toNat 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact mapped (m := s.external) (v := ip) (by rw [stored]; rfl)
  obtain ⟨ph,_,addr,byteAt,_⟩ := translate r.window lin .Memory_Execute 1 rfl
    (by decide) (by decide) rfl ctl.user rfl sp
  exact ⟨log,lin,_,createLogicalAddress_run u _ ip 8 (by decide),hl,addr,r.loadByte byteAt stored⟩

@[instance_reducible] def layout (a : Home) (live : Present) : MemoryLayout (Slot a live) :=
  { (inferInstance : MemoryLayout (View (view a live))) with
    limit := ceiling
    limit_le := by decide
    limit_room := by decide }

scoped instance (priority := high) slotLayout : MemoryLayout (Slot a live) := layout a live

scoped instance fetch : MemoryModel (Slot a live) where
  toMemoryLayout := layout a live
  ModelReady := Ok
  FetchReady := Ok
  modelReady_of_fixedPart h f eq := h.other f eq
  modelReady_fetchReady h := h.other rfl rfl
  fetchReady_afterFetches h _ := h.other rfl rfl
  fetchReady_cs h := h.window.ctl.cpu.cs
  fetchReady_lma h := h.window.ctl.cpu.efer.lma
  fetchReady_cr0 h := h.window.ctl.cr0.toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h top hb seg hs := by
    have eq : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    exact h.fetch k top hb

omit b in
theorem wide (a : Home) (live : Present) : 0x100100000 ≤ memoryLimit (Slot a live) :=
  by change 0x100100000 ≤ ceiling; decide

end JobChannel.Startup.Virtual
