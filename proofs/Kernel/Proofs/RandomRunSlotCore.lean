import Kernel.Proofs.SlotModel
import Kernel.Proofs.RandomRunOutput
import Kernel.Proofs.RandomRunMask
import Kernel.Proofs.RandomRunMix

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace RandomRun
open Kernel.Spec

def Segment (p q : Addr) (cost : Nat) : Prop :=
  ∀ {x y c}, Direct.RandomRun.Mixing x c p y → Cert cost y (Direct.RandomRun.Mixing x c q)

end RandomRun

slot_rule PrepMap.add32_ok
slot_rule PrepMap.add32X_ok
slot_rule PrepMap.add32Imm8_ok
slot_rule PrepMap.and32Imm8_ok
slot_rule RandomRun.rol32_ok
slot_rule RandomRun.rol32X_ok
slot_rule RandomRun.shrCL32_ok
slot_rule RandomRun.andCL_ok
slot_rule RandomRun.addLoad32_ok
slot_rule RandomRun.Segment.thenDo
slot_rule RandomRun.Segment.reg
slot_rule RandomRun.Segment.spill
slot_rule RandomRun.ip206c5e
slot_rule RandomRun.ip206b97
slot_rule RandomRun.ip2068d4
slot_rule RandomRun.ip2068de
slot_rule RandomRun.ip2068e5
slot_rule RandomRun.ip2068ef
slot_rule RandomRun.ip2068f6
slot_rule RandomRun.ip2068fb
slot_rule RandomRun.ip206900
slot_rule RandomRun.ip206906
slot_rule RandomRun.ip20690d
slot_rule RandomRun.ip206911
slot_rule RandomRun.ip206915
slot_rule RandomRun.ip206917
slot_rule RandomRun.ip20691e
slot_rule RandomRun.ip206924
slot_rule RandomRun.ip206928
slot_rule RandomRun.ip20692e
slot_rule RandomRun.ip206939
slot_rule RandomRun.ip20693b
slot_rule RandomRun.ip206940
slot_rule RandomRun.ip206947
slot_rule RandomRun.ip20694b
slot_rule RandomRun.ip20694e
slot_rule RandomRun.ip206952
slot_rule RandomRun.ip206b90
slot_rule RandomRun.ip206b9b
slot_rule RandomRun.ip206b9e
slot_rule RandomRun.ip206ba1
slot_rule RandomRun.ip206ba5
slot_rule RandomRun.ip206ba7
slot_rule RandomRun.ip206c52
slot_rule RandomRun.ip206c5b
slot_rule RandomRun.ip206c71
slot_rule RandomRun.ip206954
slot_rule RandomRun.ip20695a
slot_rule RandomRun.ip2069c0
slot_rule RandomRun.mix206954
slot_rule RandomRun.mix2069c0
namespace RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (BlockKey BlockCopy localStore atDisp shiftTwo OutputLoop
  addLoad32 outputNumber feedStable)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
variable {x y : View} {i : Nat}

macro "random_slot_short " site:term : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize))

macro "random_slot_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Cert.jcc $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

theorem mix20695a : Segment 0x20695a 0x20695d 1 :=
  Segment.spill ip20695a 0x123fe54 (by decide)
    (by intro y bp; direct_regs [Form.store32]; slot_guard [bp])
    (by intro y q bp; direct_regs [Form.store32]; rw [bp]; rfl)

theorem blockConstants (pc : x.pc = 0x2068d4) (sp : x.regs[4] = 0x123fdc0)
    (bp : x.regs[5] = 0x123fe90) (ptr : x.regs[6] = 0x123fea0) :
    Cert 6 x (BlockKey x 0) := by
  apply Cert.atPc pc
  slot_step ip2068d4 with [bp]
  slot_step ip2068de with [bp]
  · slot_guard [bp]
  slot_step ip2068e5 with [bp]
  slot_step ip2068ef with [bp]
  · slot_guard [bp]
  random_slot_short ip2068f6
  random_slot_short ip2068fb
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [bump]
  · simp [sp]
  · simp [bp]
  · simp [ptr]
  · exact localStore (localStore (Frame.refl _) (by decide) (by decide)) (by decide) (by decide)

theorem blockKeyWord (hi : i < 8) (h : BlockKey x i y) :
    Cert 5 y (BlockKey x (i+1)) := by
  have pc : y.pc = 0x206900 := h.ip.trans (ite_eq_right (by omega))
  have src : Inside Inputs (bump (16+4*i) + 0x629930) 4 := by
    rw [BitVec.add_comm]
    slot_guard [bump]
  have addr : (0x123fe90 : Addr) + bump (16+4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (16+4*i) := atDisp _ _ _
  have dst : Inside Workspace (0x123fdc0 + bump (16+4*i)) 4 := by slot_guard [bump]
  have num : (0x123fdc0 + bump (16+4*i)).toNat = 0x123fdc0 + (16+4*i) :=
    addr_sum 0x123fdc0 (16+4*i) (by simp; omega)
  have inc : (addSpec (bump (16+4*i)) 4#64).1 = bump (16+4*(i+1)) := by
    change bump (16+4*i) + bump 4 = _
    rw [bump_add,Nat.mul_succ,Nat.add_assoc]
  have back := bump_branch (limit := 48) (16+4*(i+1)) (by omega) (by decide)
    0x206900 0x206917
  simp only [show 16 + 4 * (i+1) = 48 ↔ i+1 = 8 by omega] at back
  apply Cert.atPc pc
  random_slot_short ip206900
  · rw [h.index]; exact src
  slot_step ip206906 with []
  · rw [h.index,h.bp,addr]; exact dst
  random_slot_short ip20690d
  random_slot_short ip206911
  random_slot_jcc ip206915 to 0x206900 else 0x206917
  apply Cert.done
  rw [h.index,h.bp,addr,inc]
  refine ⟨back,?_,?_,?_,?_,localStore h.frame (by omega) (by omega)⟩
  · simp
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.ptr]

theorem blockCounter (h : BlockKey x 8 y) : Cert 7 y (BlockCopy x 0) := by
  have pc : y.pc = 0x206917 := h.ip
  apply Cert.atPc pc
  slot_step ip206917 with [h.bp,h.ptr]
  · slot_guard [h.bp]
  slot_step ip20691e with [h.bp,h.ptr]
  · slot_guard [h.bp]
  slot_step ip206924 with [h.bp,h.ptr]
  slot_step ip206928 with [h.bp,h.ptr]
  · slot_guard [h.bp]
  slot_step ip20692e with [h.bp,h.ptr]
  · slot_guard [h.bp]
  random_slot_short ip206939
  random_slot_short ip20693b
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · direct_readback [h.bp,h.ptr]
  · repeat' first
      | exact h.frame
      | refine localStore ?_ (by decide) (by decide)
  · simp [Form.xor_self,bump]

theorem blockCopyWord (hi : i < 16) (h : BlockCopy x i y) : Cert 5 y (BlockCopy x (i+1)) := by
  have pc : y.pc = 0x206940 := h.ip.trans (ite_eq_right (by omega))
  have load : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (4*i) := atDisp _ _ _
  have store : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff80#64 =
      0x123fe10 + bump (4*i) := atDisp _ _ _
  have src : Inside Inputs (0x123fdc0 + bump (4*i)) 4 := by slot_guard [bump]
  have dst : Inside Workspace (0x123fe10 + bump (4*i)) 4 := by slot_guard [bump]
  have num : (0x123fe10 + bump (4*i)).toNat = 0x123fe10 + 4*i :=
    addr_sum 0x123fe10 (4*i) (by simp; omega)
  apply Cert.atPc pc
  random_slot_short ip206940
  · rw [h.index,h.bp,shiftTwo,load]; exact src
  slot_step ip206947 with []
  · rw [h.index,h.bp,shiftTwo,store]; exact dst
  slot_step ip20694b with [h.index,bump_next]
  random_slot_short ip20694e
  random_slot_jcc ip206952 to 0x206940 else 0x206954
  apply Cert.done
  simp only [h.bp,shiftTwo,load,store]
  refine ⟨⟨?_,?_,?_,?_,localStore h.frame (by omega) (by omega)⟩,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206940 0x206954
  · simp [h.sp]
  · simp [h.bp]
  · rw [read_past _ _ _ _ _ ?_,h.ptr]
    unfold Separate
    simp only [num,show (0x123fe00 : Addr).toNat = 0x123fe00 by rfl]
    omega
  · simp

theorem outputWord (hi : i < 16) (h : OutputLoop x i y) :
    Cert 6 y (OutputLoop x (i+1)) := by
  have pc : y.pc = 0x206b90 := h.pc.trans (ite_eq_right (by omega))
  have a : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (4*i) := atDisp _ _ _
  have b : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff80#64 =
      0x123fe10 + bump (4*i) := atDisp _ _ _
  have first : Inside Inputs (0x123fdc0 + bump (4*i)) 4 := by slot_guard [bump]
  have second : Inside Inputs (0x123fe10 + bump (4*i)) 4 := by slot_guard [bump]
  have dst : Inside Workspace (0x123fea0 + bump (4*i)) 4 := by slot_guard [bump]
  have num := outputNumber hi
  apply Cert.atPc pc
  random_slot_short ip206b90
  · rw [h.index,h.bp,shiftTwo,a]; exact first
  slot_step ip206b97 with [addLoad32]
  · rw [h.index,h.bp,shiftTwo,b]; exact second
  slot_step ip206b9b with []
  · rw [h.dest,h.index,shiftTwo]; exact dst
  slot_step ip206b9e with [h.index,bump_next]
  random_slot_short ip206ba1
  random_slot_jcc ip206ba5 to 0x206b90 else 0x206ba7
  apply Cert.done
  simp only [h.bp,h.dest,shiftTwo,a,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206b90 0x206ba7
  · simp
  · simp [h.dest]
  · simp [h.sp]
  · simp [h.bp]
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [read_back _ _ _ (by decide) (by decide)]
      exact feedStable h.frame hi
    · have prev := outputNumber (Nat.lt_trans lt hi)
      rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
      exact h.words j lt
  · refine Frame.afterWrite _ _ _ h.frame (by omega) ?_
    intro p hp lo up
    exact hp (by unfold Window; omega)

end RandomRun

slot_rule RandomRun.blockInit
slot_rule RandomRun.outputEnd
slot_rule RandomRun.output

end Kernel.Proofs.Direct.SlotModel
