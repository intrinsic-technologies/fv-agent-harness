import Kernel.Proofs.IngressRunMaskState

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions IngressFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y l r b : PlatformState} {i : Nat} {J : Strengthening}

abbrev maskOp := Borrow.and32X 0x41 0xc7

def maskFlags (m : BitVec 32) (af : Bool) : StatusFlags :=
  { OF := false, CF := false, SF := m.msb, ZF := m == 0,
    PF := evenParity (m.extractLsb' 0 8), AF := af }

theorem maskRegisters (s : View) (q : Sample) :
    (maskOp.eval s q).regs = Vector.set s.regs 15 ((maskAt s).setWidth 64) := rfl

theorem mask_status (s : View) (q : Sample) :
    (maskOp.eval s q).flags = (maskFlags (maskAt s) (oracleBit q.oracle)).store s.flags := rfl

variable [Kernel.Proofs.NetworkConfig]

theorem mask_keep (left : Issued w e sig i x l maskOp)
    (right : Issued w (withRx e rx) sig i y r maskOp)
    (keep : KeepsRegs [0] x.cpu.GPR y.cpu.GPR)
    (mask : maskAt (view x) = maskAt (view y)) : KeepsRegs [0] l.cpu.GPR r.cpu.GPR := by
  rw [left.regs,right.regs,maskRegisters,maskRegisters,mask]
  intro j hj ne
  rw [Vector.getElem_set,Vector.getElem_set]
  split
  · rfl
  · exact keep j hj ne

theorem MaskState.applyMask (h : MaskState w e rx x y) (pair : Pair J w e rx sig b i x y)
    (ip : x.cpu.RIP = 0x2097bd) (mask : maskAt (view x) = maskAt (view y))
    (pass : maskAt (view x) ≠ 0 → x.cpu.GPR[0] = y.cpu.GPR[0])
    (left : Issued w e sig i x l maskOp) (right : Issued w (withRx e rx) sig i y r maskOp) :
    MaskResult w e rx l r := by
  have book := left.residue_eq right h.aligned h.same 3 (.bits 1) (fun _ => false) rfl rfl
  have lp : l.cpu.RIP = 0x2097c0 := left.ip.trans (show x.cpu.RIP + 3 = _ by rw [ip]; rfl)
  have pc : l.cpu.RIP = r.cpu.RIP := by
    rw [left.ip,right.ip]
    exact congrArg (fun a : Addr => a + 3) h.same
  have fl : l.cpu.RFLAGS = r.cpu.RFLAGS := by
    rw [left.flags,right.flags,mask_status,mask_status,mask,h.aligned.reading_eq pair]
    exact h.aligned.overwrite _
  have keep := mask_keep left right h.keep mask
  by_cases zero : maskAt (view x) = 0
  · apply MaskState.next left right book pc fl keep
    refine .test lp ?_
    rw [left.regs,maskRegisters,zero,Vector.getElem_set_self]
    rfl
  · apply MaskState.done left book pc fl
    apply regsEqual keep
    rw [left.regs,right.regs,maskRegisters,maskRegisters,Vector.getElem_set,Vector.getElem_set]
    exact pass zero

end Kernel.Proofs.Direct.RunIngress
