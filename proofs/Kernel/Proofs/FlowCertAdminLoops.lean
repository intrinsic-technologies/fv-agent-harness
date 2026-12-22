import Kernel.Proofs.FlowCertDwords
import Kernel.Proofs.FlowCertGuardTails

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x y : View} {i head : Nat} {src : Addr}

structure QueueLoop (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if i = 128 then 0x209fc3 else 0x209fb0
  index : y.regs[1] = bump i
  regs : KeepsRegs [1] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  mem : Dwords 0x1609000 0 128 (fun _ => 0) x.ram i y.ram

theorem queueAddr (i : Nat) :
    BitVec.ofNat 64 (4*i) + 0x1609000#64 = dword 0x1609000 i :=
  BitVec.add_comm _ _

theorem queueStepPath (ax : x.regs[0] = 0) (hi : i < 128) (h : QueueLoop x i y) :
    GuardPath 4 y (QueueLoop x (i+1)) := by
  have pc : y.pc = 0x209fb0 := h.pc.trans (by simp [Nat.ne_of_lt hi])
  have eax := (h.regs 0 (by decide) (by decide)).trans ax
  have valid : Inside Dma (dword 0x1609000 i) 4 := queueInside.sub (4*i) 4 (by omega)
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr dma209fb0) rfl ?_ fun _ => ?_
  · simpa [dma32,View.ea,View.reg,h.index,scaled4,queueAddr] using valid
  simp only [dma32]
  direct_normalize
  simp only [eax,h.index,scaled4,queueAddr]
  refine GuardPath.weaken (pathTail209fb7 rfl h.index hi) ?_
  intro z t
  obtain ⟨f,hf⟩ := h.flags
  refine ⟨t.pc,t.index,h.regs.trans t.keep,?_,?_⟩
  · rw [t.flags]
    change ∃ f, (cmpSpec (bump (i+1)) (bump 128)).store y.flags = StatusFlags.store f x.flags
    rw [hf,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [t.ram]
    exact h.mem.store hi queueInside

theorem queueClearPath (pc : x.pc = 0x209fb0) (ax : x.regs[0] = 0) (cx : x.regs[1] = 0) :
    GuardPath (4*128) x (QueueLoop x 128) :=
  GuardPath.iterate (QueueLoop x) (fun lt => queueStepPath ax lt) 128 (j := 0) rfl
    ⟨pc,cx,KeepsRegs.refl _ _,
      ⟨StatusFlags.ofRFLAGS x.flags,(StatusFlags.store_ofRFLAGS _).symm⟩,.start⟩

def command (m : Ram) (src : Addr) (i : Nat) := memLoad m (dword src i) 32

structure AdminLoop (x : View) (src : Addr) (head i : Nat) (y : View) : Prop where
  pc : y.pc = if i = 16 then 0x209def else 0x209de0
  index : y.regs[1] = bump i
  regs : KeepsRegs [1,2] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  mem : Dwords (Tx.adminSqEntryAddr head) 1 16 (command x.ram src) x.ram i y.ram

theorem adminStepPath (ax : x.regs[0] = Tx.adminSqEntryAddr head) (di : x.regs[7] = src)
    (safe : Inside Workspace src 64) (hi : i < 16) (h : AdminLoop x src head i y) :
    GuardPath 5 y (AdminLoop x src head (i+1)) := by
  have pc : y.pc = 0x209de0 := h.pc.trans (by simp [Nat.ne_of_lt hi])
  have dst := (h.regs 0 (by decide) (by decide)).trans ax
  have arg := (h.regs 7 (by decide) (by decide)).trans di
  have read : Inside Workspace (dword src i) 4 := safe.sub _ _ (by omega)
  have write : Inside Dma (dword (Tx.adminSqEntryAddr head) i) 4 :=
    (adminInside head).sub _ _ (by omega)
  have val : memLoad y.ram (dword src i) 32 = command x.ram src i :=
    (h.mem.source (adminInside head)).load read
  apply GuardPath.atPc pc
  refine GuardPath.noStore ip209de0 rfl ?_ (fun _ => rfl) fun _ => ?_
  · simp [Form.load32,View.ea,View.reg,Disp.value,arg,h.index,scaled4]
    exact read.mono fun _ hp => .inl hp
  direct_normalize
  refine GuardPath.issue (.inr dma209de3) rfl ?_ fun _ => ?_
  · simp [dma32,View.ea,View.reg,Disp.value,dst,h.index,scaled4]
    exact write
  simp only [dma32]
  direct_normalize
  unfold dword at val
  simp only [dst,arg,h.index,scaled4,val]
  refine GuardPath.weaken (pathTail209de6 rfl (by simp [h.index]) hi) ?_
  intro z t
  obtain ⟨f,hf⟩ := h.flags
  refine ⟨t.pc,t.index,?_,?_,?_⟩
  · intro j hj free
    have n2 : 2 ≠ j := fun e => free (by simp [e])
    rw [t.keep j hj (by simp at free; simp [free.1])]
    simp [n2]
    exact h.regs j hj free
  · rw [t.flags]
    change ∃ f, (cmpSpec (bump (i+1)) (bump 16)).store y.flags = StatusFlags.store f x.flags
    rw [hf,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [t.ram]
    exact h.mem.store hi (adminInside head)

theorem adminCopyPath (pc : x.pc = 0x209de0) (ax : x.regs[0] = Tx.adminSqEntryAddr head)
    (cx : x.regs[1] = 1) (di : x.regs[7] = src) (safe : Inside Workspace src 64) :
    GuardPath (5*15) x (AdminLoop x src head 16) :=
  GuardPath.iterate (AdminLoop x src head) (fun lt => adminStepPath ax di safe lt) 15 (j := 1) rfl
    ⟨pc,cx,KeepsRegs.refl _ _,
      ⟨StatusFlags.ofRFLAGS x.flags,(StatusFlags.store_ofRFLAGS _).symm⟩,.start⟩

end Kernel.Proofs.Direct.FlowCert
