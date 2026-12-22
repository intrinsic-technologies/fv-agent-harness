import Kernel.Proofs.ConsoleRunFields
import Kernel.Proofs.ConsoleRunMask
import Kernel.Proofs.BorrowFormsChain
import X86Proofs.Instructions.Mov.Generated.R8M8.Step

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter NicExec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.mov_r8_m8_step_data

def mode := AddrMode.sib 6 (some 1) 0 .none

def loadDL : Form where
  bytes := [0x8a,0x14,0x0e]
  book := record 3 .load (fun _ => false)
  guard x := Inside Inputs (x.ea mode 3) 1
  eval x _ := ⟨x.pc+3,x.put 2
    (mergeGPR 8 (memLoad x.ram (x.ea mode 3) 8) (x.reg 2)),x.flags,.none⟩

theorem load_ok : Verified loadDL := by
  intro inst _ _ s h _ hc g
  have ea := effective s mode 3
  have guard : Inside Inputs (mode.addrAt s 3) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea mode 3) 1 from g)
  have rd := BusMemory.load_ram s.external (mode.addrAt s 3) 8 guard.1
  have step := IRQ.Library.X86Proofs.mov_r8_m8_step_data s h.armed [] (by simp) (by decide)
    rfl rfl rfl 2 mode (by unfold mode AddrMode.Valid; decide)
    (AddrContext.legacy s.DS mode rfl rfl).toSeg (.inr (by change (2 : Nat) < 4; decide))
    (encodedAt h hc) hc.low (h.readable guard)
  refine ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put 2 (mergeGPR 8 (memLoad s.external (mode.addrAt s 3) 8)
    ((project s).reg 2)) = _
  rw [rd,ea]
  rfl

theorem load_local : Local loadDL := by
  apply Form.local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  have rd := fr.load (a := x.ea mode 3) (n := 8) g
  change Effect.mk (x.pc+3) (x.put 2 (mergeGPR 8 (memLoad m (x.ea mode 3) 8)
    (x.reg 2))) x.flags .none = _
  rw [rd]
  rfl

theorem ip208c11 : Site 0x208c11 loadDL :=
  ⟨load_ok,load_local,by dsimp only [loadDL]; decide +kernel,by intro s t; rfl⟩

theorem ip208bfe : Site 0x208bfe (Form.load32 0 (.rip 0x421dd4)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {x : View} {i : Nat} {up : Bool} {mac : MacAddr} {count : Nat}

structure Flag (x : View) (up : Bool) (y : View) : Prop extends Borrow.RegPost x 0x208c04 [0] y where
  ax : y.regs[0].setWidth 32 = if up then 1 else 0

theorem flag (pc : x.pc = 0x208bfe) (fields : Report.Fields mac up count x.ram) :
    GuardCert 1 x (Flag x up) := by
  have eq : x.pc+6+(0x421dd4#32).signExtend 64 = 0x62a9d8 := by rw [pc]; decide
  refine .issue ip208bfe pc ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.pc+6+(0x421dd4#32).signExtend 64) 4
    rw [eq]; direct_guard []
  change GuardCert 0 ⟨x.pc+6,Vector.set x.regs 0
    ((memLoad x.ram (x.pc+6+(0x421dd4#32).signExtend 64) 32).setWidth 64),
    x.flags,x.ram⟩ _
  rw [eq,pc,fields.flag]
  refine .done ⟨⟨rfl,rfl,rfl,?_⟩,?_⟩
  · intro j hj ne
    simp at ne
    rw [Vector.getElem_set_ne _ _ (Ne.symm ne)]
  · rw [Vector.getElem_set_self]
    cases up <;> rfl

structure LoadedDL (x : View) (i : Nat) (y : View) : Prop extends Borrow.RegPost x 0x208c14 [2] y where
  dl : y.regs[2].setWidth 8 = memLoad x.ram (0x62a9c6 + bump i) 8

theorem load (pc : x.pc = 0x208c11) (si : x.regs[6] = 0x62a9c6)
    (cx : x.regs[1] = bump i) (hi : i < 6) :
    GuardCert 1 x (LoadedDL x i) := by
  have eq : x.ea mode 3 = 0x62a9c6 + bump i := by
    change x.regs[6] + (x.regs[1] <<< 0) + 0#64 = _
    rw [BitVec.shiftLeft_zero,BitVec.add_zero,si,cx]
  refine .issue ip208c11 pc ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.ea mode 3) 1
    rw [eq]
    have area : Inside Inputs 0x62a9c6 6 := by direct_guard []
    exact area.sub i 1 (by omega)
  change GuardCert 0 ⟨x.pc+3,Vector.set x.regs 2
    (mergeGPR 8 (memLoad x.ram (x.ea mode 3) 8) x.regs[2]),x.flags,x.ram⟩ _
  rw [eq,pc]
  refine .done ⟨⟨rfl,rfl,rfl,?_⟩,?_⟩
  · intro j hj ne
    simp at ne
    rw [Vector.getElem_set_ne _ _ (Ne.symm ne)]
  · rw [Vector.getElem_set_self,PrepParams.low_byte]

end Kernel.Proofs.Direct.Console.Payload
