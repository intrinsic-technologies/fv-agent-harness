import Kernel.Proofs.EgressRunAdopt
import Kernel.Proofs.LoaderBoundaryDirectionGuard

namespace Kernel.Proofs.Direct.NicAdmin.Mac.Copy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions LoaderBoundary.Direction
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {x : View} {i : Fin 6}

theorem ip209a74 : Site 0x209a74 (Form.read8 1 (.sib 3 (some 0) 0 (.d8 0x26))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.read8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209a79 : Site 0x209a79 EgressRun.copyOp :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.store8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209a7f : Site 0x209a7f (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209a82 : Site 0x209a82 (Form.jcc 5 0xf0) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def index (n : Nat) := bump n - 6#64

def next (n : Nat) : Addr := if n = 6 then 0x209a84 else 0x209a74

def Source (w : InitialWorld) (m : Ram) :=
  ∀ j : Fin 6, peek m (0x123feb8 + bump j.val) = some (MacLog.byte w j)

theorem fromReply (bx : x.regs[3] = 0x123fe98) (ax : x.regs[0] = index i.val) :
    x.ea (.sib 3 (some 0) 0 (.d8 0x26)) 5 = 0x123feb8 + bump i.val := by
  have eq : ∀ j : Fin 6, 0x123fe98#64 + index j.val + 0x26#64 = 0x123feb8 + bump j.val :=
    by decide +kernel
  change x.regs[3] + (x.regs[0] <<< (0 : Nat)) + 0x26#64 = _
  rw [bx,ax,BitVec.shiftLeft_zero]
  exact eq i

theorem toSlot (ax : x.regs[0] = index i.val) :
    x.ea (.base 0 (.d32 0x62a9cc)) 6 = MacLog.addr i := by
  have eq : ∀ j : Fin 6, index j.val + 0x62a9cc#64 = MacLog.addr j := by decide +kernel
  change x.regs[0] + 0x62a9cc#64 = _
  rw [ax]
  exact eq i

theorem writable (ax : x.regs[0] = index i.val) : EgressRun.copyOp.guard x := by
  change Inside Workspace (x.ea (.base 0 (.d32 0x62a9cc)) 6) 1
  rw [toSlot ax]
  have ok : Inside Workspace 0x62a9c6 6 := by direct_bounds
  exact ok.sub i.val 1 i.isLt

theorem get (pc : x.pc = 0x209a74) (bx : x.regs[3] = 0x123fe98)
    (ax : x.regs[0] = index i.val) (src : Source w x.ram) :
    Guard 1 x (fun y => y.pc = 0x209a79 ∧ y.regs = x.put 1 ((MacLog.byte w i).toBitVec.setWidth 64) ∧
      y.ram = x.ram) := by
  have ea := fromReply bx ax
  refine .issue (stamp _ _ _ ip209a74 rfl (by intro _ _; rfl)) pc ?_ (fun _ => .nil)
    (fun _ => .done ⟨?_,?_,rfl⟩)
  · change Inside Inputs (x.ea (.sib 3 (some 0) 0 (.d8 0x26)) 5) 1
    rw [ea]
    have ok : Inside Inputs 0x123feb8 6 := by direct_bounds
    exact ok.sub i.val 1 i.isLt
  · change x.pc + 5 = _
    rw [pc]; rfl
  · change x.put 1 ((memLoad x.ram (x.ea (.sib 3 (some 0) 0 (.d8 0x26)) 5) 8).setWidth 64) = _
    rw [ea,memLoad_8]
    change x.put 1 (((peek x.ram (0x123feb8 + bump i.val)).getD 0).toBitVec.setWidth 64) = _
    rw [src i]
    rfl

theorem loopBranch (f : StatusFlags) (j : Fin 6) :
    (if condHolds 5 (incSpec f (index j.val)).2 then (0x209a74 : Addr) else 0x209a84) =
      next (j.val+1) := by
  have ok : ∀ t : Fin 6, (if !(index t.val + 1 == 0) then (0x209a74 : Addr) else 0x209a84) =
      next (t.val+1) := by decide +kernel
  exact ok j

theorem jump {Q : View → Prop} (pc : x.pc = 0x209a82)
    (ok : Q {x with pc := if condHolds 5 (StatusFlags.ofRFLAGS x.flags)
      then 0x209a74 else 0x209a84}) :
    Guard 1 x Q := by
  have hd : (0x209a82 : Addr) + 2 + (0xf0#8).signExtend 64 = 0x209a74 := by decide
  have hf : (0x209a82 : Addr) + 2 = 0x209a84 := by decide
  refine .issue (stamp _ _ _ ip209a82 rfl (by intro _ _; rfl)) pc ?_
    (fun _ => .nil) fun _ => .done ?_
  · change _ → (x.pc + 2 + (0xf0#8).signExtend 64).toNat < 2^30
    rw [pc,hd]
    exact fun _ => by decide
  · rw [← hd,← hf,← pc] at ok
    exact ok

theorem advance (pc : x.pc = 0x209a7f) (ax : x.regs[0] = index i.val) :
    Guard 2 x (fun y => y.pc = next (i.val+1) ∧
      y.regs = x.put 0 (index (i.val+1)) ∧ y.ram = x.ram) := by
  refine .issue (stamp _ _ _ ip209a7f rfl (by intro u _; exact dfBit_store _ u.flags))
    pc trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨x.pc+3,x.put 0 ((x.regs[0]+1).setWidth 64),
    (incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[0]).2.store x.flags,x.ram⟩ _
  rw [pc,ax]
  refine jump rfl ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,loopBranch]
  · have succ : ∀ j : Fin 6, (index j.val+1).setWidth 64 = index (j.val+1) :=
      by decide +kernel
    exact congrArg (x.put 0) (succ i)

end Kernel.Proofs.Direct.NicAdmin.Mac.Copy
