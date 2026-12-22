import Kernel.Proofs.UserRunSaved
import Kernel.Proofs.UserRunSource

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {i : Fin 16} {a : PlatformState} {s : BusCpu}

theorem int1_rsp (s : BusCpu) (ip : Addr) :
    regRsp (UserFault.int1Exit s ip) = trapRsp 1 := by
  let d := UserFault.Payload.ofState s true s.RFLAGS ip none
  change (Vector.set s.GPR (gprIndex 4) d.sp)[4] = _
  rw [Vector.getElem_set,ite_eq_left (by rfl)]
  exact payload_sp d 1 rfl rfl

theorem TrapSource.int1 (h : TrapSource s) (before : BusCpu) (ip : Addr)
    (shadow : s.Event_Blocked.MOVSS_BLOCKING = before.Event_Blocked.MOVSS_BLOCKING)
    (repeatClear : s.Repeat_String_Operation = false)
    (msr : s.«MSRLIST::In_Process» = false) :
    TrapCpu (normalExit before (UserFault.int1Exit s ip)) := by
  have flags := RunNmi.flags_clear s.RFLAGS
  have rsp := int1_rsp s ip
  have hv : UserFault.Hardware 1 := by unfold UserFault.Hardware; decide
  unfold normalExit
  split
  all_goals
    refine ⟨h.segments.transfer rfl rfl rfl rfl,rfl,rfl,.inr ⟨s.SS,rfl⟩,
      h.stack,h.ssCode,h.ssData,
      ⟨rfl,h.active,rfl,?_,rfl,rfl,rfl,h.busLock,⟨flags.1⟩,⟨flags.2.2.2.1⟩,repeatClear,msr⟩,
      h.event,h.free,h.aet,flags.2.1,flags.2.2.1,flags.2.2.2.2,h.vmx,
      ⟨1,hv,rfl,rsp⟩⟩
  · rfl
  · rename_i clear
    exact shadow.trans (Bool.eq_false_iff.mpr clear)

def int1Input (s : BusCpu) (n : Nat) (ip : Addr) : BusCpu :=
  {finishDecoded false (afterFetches (fetchInput s) n) with Next_IP := ip}

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.int1 (h : Source i a) (e : PlatformEnv) (n : Nat) (ip : Addr) :
    let s := input e a
    let t := normalExit s (UserFault.int1Exit (int1Input s n ip) ip)
    TrapCpu t ∧ SavedCpu t := by
  let s := input e a
  let v := int1Input s n ip
  have pre : TrapSource v :=
    ⟨h.segments.transfer rfl rfl rfl rfl,h.event,h.free,h.aet,h.slot.user.active,h.slot.user.vmx,
      h.roles.stack,h.ssCode,h.ssData,h.busLock⟩
  exact ⟨pre.int1 s ip rfl rfl h.msr,(int1_saved (s := v) ip h.roles.cs).normal s rfl⟩

end Kernel.Proofs.Direct.UserRun
