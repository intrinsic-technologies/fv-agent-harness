import Kernel.Proofs.EgressRunChargeStores

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {s : Addr} {x y : View}

theorem verdict (ip : x.pc = 0x209523) :
    Cert 2 x (fun y =>
      y.pc = (if x.regs[0] = 0 then 0x2095bf else 0x20952c) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc ip
  slot_step ip209523 with []
  refine Cert.jcc32 ip209526 0x2095bf 0x20952c (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rw [Direct.Form.test_equal]
  simp

structure Stack (s : Addr) : Prop where
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat + 16 ≤ 0x1240000

theorem Stack.ofCaller (low : 0x1220010 ≤ x.regs[4].toNat)
    (high : x.regs[4].toNat ≤ 0x1240000) :
    Stack (x.regs[4] - 16) ∧ x.regs[4] = (x.regs[4] - 16) + 8 + 8 := by
  refine ⟨?_,?_⟩
  · have h : (16 : Addr) ≤ x.regs[4] := BitVec.le_def.mpr (show 16 ≤ x.regs[4].toNat by omega)
    constructor <;> rw [BitVec.toNat_sub_of_le h,show (16 : Addr).toNat = 16 from rfl] <;> omega
  · rw [BitVec.add_assoc,show (8 : Addr)+8 = 16 from rfl,BitVec.sub_add_cancel]

theorem Stack.succ (h : Stack s) : (s+8).toNat = s.toNat + 8 :=
  addr_sum s 8 (by have := h.hi; omega)

theorem Stack.first (h : Stack s) : Inside Workspace s 8 := by
  have lo := h.lo
  have hi := h.hi
  exact ⟨by omega,by omega,fun _ l r => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.second (h : Stack s) : Inside Workspace (s+8) 8 := by
  have lo := h.lo
  have hi := h.hi
  unfold Inside Workspace
  rw [h.succ]
  exact ⟨by omega,by omega,fun _ l r => .inr (.inl ⟨by omega,by omega⟩)⟩

def entry (x : View) (s : Addr) : View :=
  let regs := (x.put 7 x.regs[3]).set (gprIndex 4) s
  ⟨0x2077e4,regs.set (gprIndex 5) s,x.flags,
    memStore (memStore x.ram (s+8) (0x209534 : Addr)) s x.regs[5]⟩

def output (x : View) : Ram := if denied x then x.ram else charged x

theorem output_load {a : Addr} (ha : 0x1220000 ≤ a.toNat) (hb : a.toNat+8 ≤ 0x1240000) :
    memLoad (output x) a 64 = memLoad x.ram a 64 := by
  unfold output
  split
  · rfl
  · unfold charged
    rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
    all_goals simp [Separate]; omega

theorem saved (x : View) (h : Stack s) :
    memLoad (output (entry x s)) s 64 = x.regs[5] ∧
    memLoad (output (entry x s)) (s + 8) 64 = 0x209534 := by
  have lo := h.lo
  have hi := h.hi
  have next := h.succ
  rw [output_load lo (by omega),output_load (a := s+8) (by omega) (by omega)]
  unfold entry
  dsimp only
  rw [word64_at,read_past _ _ _ _ _ ?_,word64_at]
  · exact ⟨rfl,rfl⟩
  · unfold Separate; omega

structure Returned (x : View) (s : Addr) (z : View) : Prop where
  pc : z.pc = 0x209534
  ax : z.regs[0] = if denied (entry x s) then 0 else 1
  regs : KeepsRegs [0,1,2,6,7,8] x.regs z.regs
  ram : z.ram = output (entry x s)

theorem leave (sp : x.regs[4] = s + 8 + 8) (stack : Stack s)
    (h : Updated (entry x s) y) : Cert 2 y (Returned x s) := by
  have top : y.regs[4] = s := by
    rw [h.regs 4 (by decide) (by decide)]
    simp [entry,View.put]
  have old : memLoad y.ram s 64 = x.regs[5] := by rw [h.ram]; exact (saved x stack).1
  have ret : memLoad y.ram (s+8) 64 = 0x209534 := by rw [h.ram]; exact (saved x stack).2
  have first : Inside Inputs s 8 := stack.first.mono fun _ => Workspace.input
  have second : Inside Inputs (s+8) 8 := stack.second.mono fun _ => Workspace.input
  apply Cert.atPc h.pc
  slot_step ip20782e with []
  · rw [top]; exact first
  refine Cert.retTo ip20782f 0x209534 (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,top] using second
  · simpa [View.sp,View.reg,top] using ret
  apply Cert.done
  refine ⟨rfl,by simpa [View.put] using h.ax,?_,h.ram⟩
  intro j hj free
  by_cases j4 : j = 4
  · subst j; simp [View.put,View.sp,View.reg,top,sp]
  by_cases j5 : j = 5
  · subst j; simp [View.put,top,old]
  have same := h.regs j hj (by simp at free ⊢; omega)
  have j7 : j ≠ 7 := by simp at free; omega
  simp [View.put,Ne.symm j4,Ne.symm j5,Ne.symm j7,same,entry]

def cost (x : View) (s : Addr) :=
  4 + ((6 + checks (entry x s) + changes (entry x s)) + 2)

end Kernel.Proofs.Direct.SlotModel.EgressRun
