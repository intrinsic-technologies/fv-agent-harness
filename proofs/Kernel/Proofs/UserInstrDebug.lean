import Kernel.Proofs.PairBoot
import Kernel.Proofs.UserAccessOrdinary
import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.UserFaultDebug
import Kernel.Proofs.UserFaultExit

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def BusLockOff {σ : Type} (s : X86.State σ) : Prop :=
  s.IA32_DEBUGCTL.extractLsb' 2 1 = 0

namespace BusLockOff
variable {σ τ : Type} {s : X86.State σ} {t : X86.State τ}

theorem boot [NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    (hb : Booted pin w e b) : BusLockOff b.cpu := by
  obtain ⟨d,hd,_⟩ := (entry hb).memory
  rw [boot_entry_eq hb hd]
  change (default : X86.State Ram).IA32_DEBUGCTL.extractLsb' 2 1 = 0
  decide +kernel

theorem transfer (h : BusLockOff s) (eq : t.IA32_DEBUGCTL = s.IA32_DEBUGCTL) :
    BusLockOff t := by
  unfold BusLockOff
  rw [eq]
  exact h

theorem fixed (h : BusLockOff s) (eq : fixedPart t = fixedPart s) : BusLockOff t :=
  h.transfer (congrArg (·.IA32_DEBUGCTL) eq)

theorem check [inst : Bindings] (h : BusLockOff s) (env : Walk.PlatformControls inst)
    (pa : Addr) (n : Int) (mt : Memory_Type) :
    (Check_Bus_Lock_Trap pa n mt).run s = (.ok (),s) := by
  obtain ⟨b,hb⟩ := env.features s CPUID_BUS_LOCK_DETECT_Encoding
  have feature : (CPUID_BUS_LOCK_DETECT : Runtime.SpecM X86.Exception (X86.State σ) Bool).run s =
      (.ok b,s) := by
    unfold CPUID_BUS_LOCK_DETECT
    exact readCPUIDFeature_run hb
  unfold Check_Bus_Lock_Trap
  spec_bind_with feature
  cases b
  · rfl
  · have clear : IA32_DEBUGCTL.BUS_LOCK_DETECT.run s = (.ok 0,s) := by
      rw [← show s.IA32_DEBUGCTL.extractLsb' 2 1 = 0 from h]
      rfl
    spec_bind_with clear
    rfl

private theorem low (a : Addr) (j : Nat) (lt : j < 2) :
    (Runtime.setSlice a j 1 0).extractLsb' 2 1 = a.extractLsb' 2 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',getLsbD_setSlice_one _ _ _ _ (by omega)]

variable {u : BusCpu}

theorem debugFault (h : BusLockOff u) : BusLockOff (UserFault.debugFault u) :=
  (low u.IA32_DEBUGCTL 1 (by decide)).trans h

theorem prepared (h : BusLockOff u) (lam : Bool) (v : Int) (a : Addr) :
    BusLockOff (UserFault.prepared u lam v a) := by
  change (if v == DB_Exception then
    Runtime.setSlice (Runtime.setSlice u.IA32_DEBUGCTL 0 1 0) 1 1 0 else
    u.IA32_DEBUGCTL).extractLsb' 2 1 = 0
  split
  · rw [low _ 1 (by decide),low _ 0 (by decide)]
    exact h
  · exact h

theorem faultExit (h : BusLockOff u) (lam : Bool) (info : Exception_Info)
    (hv : UserFault.Hardware info.vector) :
    BusLockOff (UserFault.faultExit u lam info hv) :=
  (h.prepared lam info.vector info.linear_address).transfer rfl

theorem int1Exit (h : BusLockOff u) (ip : Addr) :
    BusLockOff (UserFault.int1Exit u ip) :=
  h.transfer rfl

end BusLockOff

structure RetainDebug (s t : BusCpu) : Prop where
  ssCode : s.SS.is_code.isSome → t.SS.is_code.isSome
  ssData : s.SS.is_64bit_mode_data_segment.isSome → t.SS.is_64bit_mode_data_segment.isSome
  off : BusLockOff s → BusLockOff t
  busLock : BusLockOff s → s.Debug_Bus_Lock_Trap_Detected = false →
    t.Debug_Bus_Lock_Trap_Detected = false
  taskSwitch : s.Debug_Task_Switch_Trap_Detected = false → t.Debug_Task_Switch_Trap_Detected = false
  breakpoint : s.Debug_Breakpoint_Trap_Detected = false → t.Debug_Breakpoint_Trap_Detected = false
  msr : s.«MSRLIST::In_Process» = false → t.«MSRLIST::In_Process» = false

  mxcsr : s.MXCSR.extractLsb' 16 16 = 0 → t.MXCSR.extractLsb' 16 16 = 0
  data : UserAccess.OrdinaryData s → UserAccess.OrdinaryData t
  stack : t.CPL = 3 → UserAccess.Ordinary s.SS → UserAccess.Ordinary t.SS
  flatStack : s.SS.is_64bit_mode_data_segment = some false →
    t.SS.is_64bit_mode_data_segment = some false
  stackCode : s.SS.is_code = some false → t.SS.is_code = some false

theorem RetainDebug.fixed {s t : BusCpu} (eq : fixedPart t = fixedPart s) (mx : t.MXCSR = s.MXCSR) :
    RetainDebug s t := by
  have ss : t.SS = s.SS := congrArg (·.SS) eq
  refine ⟨?_,?_,fun h => h.fixed eq,
    fun _ h => (congrArg (·.Debug_Bus_Lock_Trap_Detected) eq).trans h,
    fun h => (congrArg (·.Debug_Task_Switch_Trap_Detected) eq).trans h,
    fun h => (congrArg (·.Debug_Breakpoint_Trap_Detected) eq).trans h,
    fun h => (congrArg (·.«MSRLIST::In_Process») eq).trans h,
    fun h => by rw [mx]; exact h,fun h => h.transfer (congrArg (·.DS) eq)
      (congrArg (·.ES) eq) (congrArg (·.FS) eq) (congrArg (·.GS) eq),
    fun _ => ?_,?_,?_⟩ <;> rw [ss] <;> exact id

theorem RetainDebug.trans {s t u : BusCpu} (a : RetainDebug s t) (b : RetainDebug t u)
    (active : u.CPL = 3 → t.CPL = 3) : RetainDebug s u :=
  ⟨fun h => b.ssCode (a.ssCode h),fun h => b.ssData (a.ssData h),
   fun h => b.off (a.off h),fun h lock => b.busLock (a.off h) (a.busLock h lock),
   fun h => b.taskSwitch (a.taskSwitch h),fun h => b.breakpoint (a.breakpoint h),
   fun h => b.msr (a.msr h),fun h => b.mxcsr (a.mxcsr h),fun h => b.data (a.data h),
   fun user h => b.stack user (a.stack (active user) h),fun h => b.flatStack (a.flatStack h),
   fun h => b.stackCode (a.stackCode h)⟩

theorem RetainDebug.int1Exit (s : BusCpu) (ip : Addr) :
    RetainDebug s (UserFault.int1Exit s ip) :=
  ⟨id,id,fun h => h.int1Exit ip,fun _ => id,fun _ => rfl,fun _ => rfl,id,id,
   fun h => h.transfer rfl rfl rfl rfl,fun _ _ => .null s.SS,id,id⟩

theorem RetainDebug.syscall (s : BusCpu) (ip : Addr) :
    RetainDebug s (SysTransition.enter s ip) :=
  ⟨fun _ => rfl,fun _ => rfl,fun h => h.transfer rfl,fun _ => id,id,id,id,id,
   fun h => h.transfer rfl rfl rfl rfl,fun bad => by
     change (0 : Int) = 3 at bad
     contradiction,fun _ => rfl,fun _ => rfl⟩

end Kernel.Proofs.Direct.UserInstr
