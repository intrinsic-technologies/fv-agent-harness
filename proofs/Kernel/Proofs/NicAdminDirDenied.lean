import Kernel.Proofs.SlotModelHistoryPid

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204d20 : Site 0x204d20 (cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip204d27 : Site 0x204d27 (Form.jcc 4 0x2d) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204d56 : Site 0x204d56 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204d5d : Site 0x204d5d (Form.ret) :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

theorem ip204e80 : Site 0x204e80 (cmpDword (.base 7 (.d32 708)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip204e87 : Site 0x204e87 (Form.jcc32 4 0x109) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204f96 : Site 0x204f96 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204f9d : Site 0x204f9d (Form.ret) :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip204d20
slot_rule ProcessRun.ip204d27
slot_rule ProcessRun.ip204d56
slot_rule ProcessRun.ip204d5d
slot_rule ProcessRun.ip204e80
slot_rule ProcessRun.ip204e87
slot_rule ProcessRun.ip204f96
slot_rule ProcessRun.ip204f9d
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped popped_keep popped_sp
  popped_bp Rejected Answer)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

slot_history Safe.routeChdir
slot_history Safe.routeGetcwd
slot_history Safe.tail2084ec
slot_history Safe.tail2084f8

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip dst : Addr}
  {x y z v : View}

theorem flags_taken (fl : Addr) :
    condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec (0 : BitVec 32) 0).store fl)) = true := by
  rw [StatusFlags.ofRFLAGS_store]
  exact (cap_zero 0).trans (by decide)

theorem chdirDenied (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    SysTransition.History.Safe.Proof 4 ⟨0x204d20,rs,fl,m⟩
      (Denied rs m 0xfffffffffffffff3) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip204d20 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof 3
      ⟨0x204d27,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl,cap]
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204d27 rfl sameMx)
      0x204d56 0x204d29 (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x204d56) ?ip ?go
    case ip =>
      show (if condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec (0 : BitVec 32) 0).store fl))
        then (0x204d56 : Addr) else 0x204d29) = 0x204d56
      rw [flags_taken]
      rfl
    case go =>
      try dsimp only
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d56 rfl sameMx) with [sp]
      refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip204d5d rfl sameMx)
        0x200cae (by decide) rfl ?_ ?_ ?_
      all_goals try direct_normalize
      · slot_guard [sp]
      · simpa [sp] using ret
      apply AvoidCert.done
      try simp only [sp]
      refine ⟨rfl,by simp,by simp,?_,rfl⟩
      intro t ht keep
      simp at keep
      simp [Ne.symm keep.1,Ne.symm keep.2]

theorem getcwdDenied (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    SysTransition.History.Safe.Proof 4 ⟨0x204e80,rs,fl,m⟩
      (Denied rs m 0xfffffffffffffff3) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip204e80 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof 3
      ⟨0x204e87,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl,cap]
    refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204e87 rfl sameMx)
      0x204f96 0x204e8d (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x204f96) ?ip ?go
    case ip =>
      show (if condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec (0 : BitVec 32) 0).store fl))
        then (0x204f96 : Addr) else 0x204e8d) = 0x204f96
      rw [flags_taken]
      rfl
    case go =>
      try dsimp only
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f96 rfl sameMx) with [sp]
      refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip204f9d rfl sameMx)
        0x200cae (by decide) rfl ?_ ?_ ?_
      all_goals try direct_normalize
      · slot_guard [sp]
      · simpa [sp] using ret
      apply AvoidCert.done
      try simp only [sp]
      refine ⟨rfl,by simp,by simp,?_,rfl⟩
      intro t ht keep
      simp at keep
      simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
