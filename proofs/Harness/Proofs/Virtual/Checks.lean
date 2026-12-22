import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Virtual.Ready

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

theorem Ok.canonical (h : Ok s) (v : Address) (n : Nat) (pos : 0 < n)
    (high : v.toNat+n ≤ ceiling) (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode v ((n : Int)*8) ignore).run s = (.ok true,s) := by
  have ctl := h.window.ctl
  have bound : ceiling = 0x104000000 := by decide
  refine isCanonicalWrtPagingMode_run_of_position s v n ctl.cr0.pg ctl.cr4.pae
    ctl.cr4.la57 ctl.lme (cpuidLAM_run_any s h.lam) pos
    (canonical48_run (.inl (by omega))) (canonical48_run (.inl ?_)) ignore
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Ok.lass_ok (h : Ok s) (l : Address_Translation) :
    (Check_LASS_Violation l).run s = (.ok (), s) := by
  have hc : (CPUID_LASS : Runtime.SpecM X86.Exception (Cpu a live) Bool).run s = (.ok false,s) := by
    unfold CPUID_LASS
    exact readCPUIDFeature_run h.lass
  unfold Check_LASS_Violation
  refine (specM_bind_run _ _ hc).trans ?_
  rfl

theorem Ok.align_ok (h : Ok s) :
    Is_Alignment_Checking_Enabled.run s = (.ok false,s) := by
  have c : Prelude.SupportedIntegerCR0 s.CR0 := h.window.ctl.cr0
  simp [Is_Alignment_Checking_Enabled, X86.CR0.AM, X86.RFLAGS.AC, get, getThe, liftM, bind,
    ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont, MonadStateOf.get,
    monadLift, MonadLift.monadLift, pure, ExceptT.pure, StateT.pure, StateT.get, ExceptT.lift,
    Functor.map, StateT.map, Bind.bind, x86_runtime, HAnd.hAnd, AndOp.and, strictAnd,
    supportedIntegerCR0_extractLsb_am c]

omit b in
theorem mapped {v : Address} {m : Slot a live} (p : (PhysicalMemory.read m v).isSome) :
    IsMapped live v.toNat := by
  change (((view a live).vaToPa v).bind fun pa => m.ram[pa]?).isSome = true at p
  cases hx : (view a live).vaToPa v with
  | none => simp [hx] at p
  | some pa => exact (translates.mp hx).1

theorem Ok.loadByte {ph : Address_Translation} {ip : Address} {byte : UInt8}
    (h : Ok s) (addr : IdentityAccess ph ip 1)
    (stored : PhysicalMemory.read s.external ip = some byte) :
    (Physical_Mem_Fetch ph).run s = (.ok byte.toBitVec,s) := by
  have notSplit : ph.is_split_access = false := by
    cases eq : ph.is_split_access
    · rfl
    · have := addr.split eq
      omega
  have head : ph.translation1.physical_address = ip := by
    have x := addr.byte 0
    simp only [physicalByteAddress,notSplit,Bool.false_and,Bool.false_eq_true,↓reduceIte] at x
    exact (BitVec.add_zero (show BitVec 64 from ph.translation1.physical_address)).symm.trans
      (x.trans (BitVec.add_zero ip))
  have smrr : Prelude.SMRRUnblocked b s := h.window.ctl.smrr
  unfold Physical_Mem_Fetch X86.__Physical_Mem_Fetch
  apply specM_liftNoSourceException_run
  change (do
    let result ← readPhysicalByte ph.translation1.physical_address
    pure result.toBitVec).run s = _
  rw [head,specM_bind_run _ _ (readPhysicalByte_run s smrr ip byte stored)]
  rfl

end JobChannel.Startup.Virtual
