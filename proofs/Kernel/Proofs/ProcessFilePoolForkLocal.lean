import Kernel.Proofs.ProcessFilePoolForkTrack

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.ProcessFilePool (Slots Headers)
open Direct.ProcessFilePool.Fork (Scope Extra Cert Growth)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ChildN Stamped mark)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {p c : Fin 16} {pid : BitVec 32} {x : View} {d : Fin 32}

def Local (c : Fin 16) (q : Addr) : Prop :=
  Window (0x20d210 + 912 * c.val + 692) 24 q ∨ Window (0x20d210 + 912 * c.val + 776) 128 q

theorem insideExtra (c : Fin 16) {a : Addr} {n : Nat} {v : BitVec n} (h : Inside (Local c) a (n/8)) :
    Avoids (Extra c) (Write.store a v).journal := by
  have sub : ∀ q, Local c q → ChildN c q := fun _ u => u.imp_right Or.inl
  have old := ForkTame.insideP c (v := v) (h.mono sub)
  refine .store old.1 ?_ (by have := h.1; omega)
  intro q win keep
  have loc := h.2.2 q win.1 win.2
  rcases keep with ⟨_,no⟩ | ⟨peer,hd⟩
  · exact no (sub q loc)
  have other : c.val ≠ 1 := fun eq => peer (Fin.ext eq)
  have := c.isLt
  unfold Local Window at loc
  unfold Headers Slots Window at hd
  omega

theorem identStore (c : Fin 16) (off : Nat) (h : 692 ≤ off ∧ off + 4 ≤ 716) (v : BitVec 32) :
    Avoids (Extra c) (Write.store (fieldAddr c off) v).journal := by
  have := field_nat c (off := off) (by omega)
  apply insideExtra
  refine ⟨by omega,by omega,fun _ lo hi => .inl ?_⟩
  unfold Window
  omega

theorem inheritK (pc : x.pc = 0x2014f0) (idx : x.regs[12] = forkOff c.val)
    (src : x.regs[3] = entryAddr p) (ax : x.regs[0] = pid.setWidth 64)
    (pre : InheritSource x.ram p c) (nz : pid ≠ 0) :
    Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert c 10 x
      (Inherited x p c pid) := by
  have a692 : forkOff c.val + 0x20d4c4#64 = fieldAddr c 692 := ProcRecovery.fork_field c 692
  have a696 : forkOff c.val + 0x20d4c8#64 = fieldAddr c 696 := ProcRecovery.fork_field c 696
  have a700 : forkOff c.val + 0x20d4cc#64 = fieldAddr c 700 := ProcRecovery.fork_field c 700
  have a704 : forkOff c.val + 0x20d4d0#64 = fieldAddr c 704 := ProcRecovery.fork_field c 704
  have a708 : forkOff c.val + 0x20d4d4#64 = fieldAddr c 708 := ProcRecovery.fork_field c 708
  have a712 : forkOff c.val + 0x20d4d8#64 = fieldAddr c 712 := ProcRecovery.fork_field c 712
  apply Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.extra
  apply AvoidCert.atPc pc
  tame_step ip2014f0 with [idx,a692,ax]
  · exact proc_write c (off := 692) (n := 4) (by decide)
  · exact identStore c 692 (by decide) _
  tame_step ip2014f8 with [src]
  · exact proc_input p (off := 692) (n := 4) (by decide)
  tame_step ip2014fe with [idx,a696]
  · exact proc_write c (off := 696) (n := 4) (by decide)
  · exact identStore c 696 (by decide) _
  tame_step ip201506 with [src]
  · exact proc_input p (off := 700) (n := 4) (by decide)
  tame_step ip20150c with [idx,a700]
  · exact proc_write c (off := 700) (n := 4) (by decide)
  · exact identStore c 700 (by decide) _
  tame_step ip201514 with [idx,a704]
  · exact proc_write c (off := 704) (n := 4) (by decide)
  · exact identStore c 704 (by decide) _
  tame_step ip201520 with [src]
  · exact proc_input p (off := 708) (n := 4) (by decide)
  tame_step ip201526 with [idx,a708]
  · exact proc_write c (off := 708) (n := 4) (by decide)
  · exact identStore c 708 (by decide) _
  tame_step ip20152e with [src]
  · exact proc_input p (off := 712) (n := 4) (by decide)
  tame_step ip201534 with [idx,a712]
  · exact proc_write c (off := 712) (n := 4) (by decide)
  · exact identStore c 712 (by decide) _
  apply AvoidCert.done
  obtain ⟨prepared,ppid⟩ := pre.prepared nz
  refine ⟨rfl,?_,rfl,prepared,ppid⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Fork.PoolFork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRecovery Kernel.Proofs.Direct.FsRecovery.Fork
open Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork (Local insideExtra)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.ProcessFilePool.Fork (Scope Growth)
open Kernel.Proofs.Direct.SlotModel.ForkTame (Stamped mark)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {p c : Fin 16} {x : View} {d : Fin 32}
local notation "lm" => KernelLinkMap.pinned

theorem fdRegion (c : Fin 16) (d : Fin 32) : Inside (SlotModel.ProcessRun.PoolFork.Local c) (fdAddr lm c d) 4 := by
  unfold Inside
  rw [descriptor_nat]
  have := c.isLt
  have := d.isLt
  exact ⟨by omega,by omega,fun _ _ _ => .inr (by unfold Window; omega)⟩

theorem copyP (pc : x.pc = 0x20864e) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert c 2 x
      (Copied x p c d) := by
  have read : Inside Inputs (fdAddr lm p d) 4 := (slot p d).mono fun _ => Workspace.input
  have write := slot c d
  have writeC := fdRegion c d
  rw [descriptor_addr] at read write writeC
  apply Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.extra
  apply AvoidCert.atPc pc
  tame_step ip20864e with [src,index]
  · exact read
  tame_step ip208655 with [dst,index]
  · exact write
  · exact insideExtra c writeC
  apply AvoidCert.done
  refine ⟨rfl, ?_, ?_⟩
  · intro j hj free
    have ne : 1 ≠ j := fun h => free (by simp [h])
    simp [ne]
  · simp [Direct.FsRecovery.entry,descriptor_addr]

theorem clearP (pc : x.pc = 0x208630) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (dst : x.regs[7] = proc lm c) :
    Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert c 1 x
      (fun y => y.pc = 0x20863b ∧ y.regs = x.regs ∧ y.ram = memStore x.ram (fdAddr lm c d) 0#32) := by
  apply Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.extra
  apply AvoidCert.atPc pc
  tame_step ip208630 with [storeImm32,dst,index,slot_addr]
  · exact slot c d
  · exact insideExtra c (fdRegion c d)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem scopeRef (c : Fin 16) {j : Nat} (hj : j < 128) (v : BitVec 32) :
    Avoids (Scope c) (Write.store (openFileAddr lm j) v).journal := by
  have h := refChild c hj
  refine .store (ForkTame.insideP c (v := v) h).1 ?_ (by have := h.1; omega)
  exact fun q win keep => keep.2 (h.2.2 q win.1 win.2)

theorem incrementP (c : Fin 16) {j : Nat} (hj : j < 128) (pc : x.pc = 0x20866f)
    (rcx : x.regs[1] = BitVec.ofNat 64 (3*j)) :
    Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert c 2 x (fun y => y.pc = 0x20863b ∧ y.regs = x.regs ∧
      y.ram = Kernel.Proofs.Direct.FsRecovery.bump x.ram (j+1)) := by
  have one : AvoidCert (Scope c) Stamped 1 x (fun y => y.pc = 0x208676 ∧ y.regs = x.regs ∧
      y.ram = Kernel.Proofs.Direct.FsRecovery.bump x.ram (j+1)) := by
    apply AvoidCert.atPc pc
    tame_step ip20866f with [incMem32,rcx,ref_addr]
    · exact ref_slot j hj
    · exact scopeRef c hj _
    exact .done ⟨rfl,rfl,by simp [Kernel.Proofs.Direct.FsRecovery.bump]⟩
  refine (Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.one one ?_).bind (k := 1) ?_
  · rintro y ⟨_,_,mem⟩
    rw [mem]
    exact Growth.bump x.ram ⟨j,hj⟩
  rintro y ⟨ip,regs,ram⟩
  refine Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.jump (mark _ _ ip208676 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20863b (by decide +kernel) (by decide) ip ?_
  exact .done ⟨rfl,regs,ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Fork.PoolFork
