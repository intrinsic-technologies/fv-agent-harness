import Kernel.Proofs.FamilySites
import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.ProcessRunExecGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessExit
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

omit [Kernel.Proofs.NetworkConfig] in
theorem ip201d60 : Site 0x201d60 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip201d61 : Site 0x201d61 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip201d6a : Site 0x201d6a (Form.call 0xfffff201) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessExit

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessExit.ip201d60
slot_rule ProcessExit.ip201d61
slot_rule ProcessExit.ip201d6a

namespace ProcessExit
omit [Kernel.Proofs.NetworkConfig] in
theorem ip201d64 : Site 0x201d64 (Direct.PrepPci.shl32 0xe6 8) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip201d67 : Site 0x201d67 (Direct.ProcRecovery.movzx16 0xf6) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Direct.ProcRecovery.movzx16_local _,by decide +kernel,by intro s t; rfl⟩
end ProcessExit

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep OutsideCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

slot_history Safe.routeExitGroup
slot_history Safe.tail2084e6

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x u : View}

def exitStack (rs : Regs) (m : Ram) : Ram :=
  memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 (0x201d6f : Addr)

omit [Kernel.Proofs.NetworkConfig] in
theorem exitStack_frame (rs : Regs) (m : Ram) :
    Frame (fun p => ¬ Window 0x123ff08 16 p) m (exitStack rs m) := by
  direct_frame [exitStack]

omit [Kernel.Proofs.NetworkConfig] in
theorem exitStack_ret (rs : Regs) (m : Ram) :
    memLoad (exitStack rs m) 0x123ff08 64 = 0x201d6f := by
  direct_readback [exitStack]

structure ExitRoute (i : Fin 16) (x u : View) : Prop where
  target : u.pc = 0x201d60
  code : u.regs[6] = x.regs[7]
  fresh : ∃ y, Fresh i x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧
    u.ram = SysTransition.pushed y

theorem exit_route (o : Origin s j i ip x) (nr : regRax (s j).cpu = 25) :
    SysTransition.History.Safe.Proof 183 x (ExitRoute i x) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x2084e6 (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeExitGroup
  apply AvoidCert.bind (k := 2) (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail2084e6 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  obtain ⟨_,first,_,_,_⟩ := f.arguments
  refine ⟨pc,?_,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩
  rw [regs]
  exact (popped_keep z 6 (by decide) (by decide)).trans (h.first.trans first)

omit [Kernel.Proofs.NetworkConfig] in
theorem exit_enter (rs : Regs) (fl : Addr) (m : Ram) (sp : rs[4] = 0x123ff18) :
    SysTransition.History.Safe.Proof 5 ⟨0x201d60,rs,fl,m⟩
      (fun y => y.pc = 0x200f70 ∧ y.regs[4] = 0x123ff08 ∧ y.regs[7] = rs[7] ∧
        y.ram = exitStack rs m) := by
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d60 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d61 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d64 rfl sameMx) with
    [sp,Direct.PrepPci.shl32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d67 rfl sameMx) with
    [sp,Direct.ProcRecovery.movzx16]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessExit.ip201d6a rfl sameMx) 0x200f70 0x201d6f
    (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · simp
  · simp [exitStack]

structure ExitCall (i : Fin 16) (x z : View) : Prop where
  pc : z.pc = 0x200f70
  sp : z.regs[4] = 0x123ff08
  arg : z.regs[7] = entryAddr i
  ret : memLoad z.ram 0x123ff08 64 = 0x201d6f
  frame : Frame (fun p => OutsideCall i p ∧ ¬ Window 0x123ff08 16 p) x.ram z.ram

end Kernel.Proofs.Direct.SlotModel.ProcessExit
