import Kernel.Proofs.FamilyForkTameSuccess

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ChildN (c : Fin 16) (p : Addr) : Prop :=
  Window (0x20d210 + 912 * c.val + 692) 24 p ∨ Window (0x20d210 + 912 * c.val + 776) 128 p ∨
    (0x211d60 ≤ p.toNat ∧ p.toNat < 0x212960)

def PSet (c : Fin 16) (p : Addr) : Prop := ForkSet p ∧ ¬ ChildN c p

def KSet (c : Fin 16) (p : Addr) : Prop := HighCert.ForkKT p ∧ ¬ ChildN c p

theorem identStore (c : Fin 16) (off : Nat) (h : 692 ≤ off ∧ off + 4 ≤ 716) (v : BitVec 32) :
    Avoids (PSet c) (Write.store (fieldAddr c off) v).journal := by
  have hf := field_nat c (off := off) (by omega)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp ⟨_,notN⟩
    apply notN
    left
    unfold Window at hp ⊢
    omega

theorem PSet.sub (c : Fin 16) {p : Addr} (h : PSet c p) : ForkSet p := h.1

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K P : Addr → Prop}
  {n : Nat} {x : View} {Q : View → Prop}

theorem ForkTrack.ofAvoidGen
    (h : AvoidCert P Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped n x Q)
    (sub : ∀ p, K p → P p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p) : ForkTrack w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    refine .issue site.original.site ⟨site.skip,site.other⟩ site.original.stable ip g ?_ ih
    intro q p v mem hk
    rcases sub p hk with hp | mac | flag
    · exact (safe q).2 p v mem hp
    · exact ((safe q).1 p v mem).1 mac
    · exact ((safe q).1 p v mem).2 flag

theorem KSet.split {c : Fin 16} {p : Addr} (h : Kernel.Proofs.Direct.SlotModel.ForkTame.KSet c p) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.PSet c p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p := by
  obtain ⟨hk,hn⟩ := h
  rcases hk with hp | mac | flag
  · exact .inl ⟨hp,hn⟩
  · exact .inr (.inl mac)
  · exact .inr (.inr flag)

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (PidBound AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {p c : Fin 16} {m n : Ram} {s : TraceStates} {k : Nat} {pid : BitVec 32} {x : View}

theorem inheritK (pc : x.pc = 0x2014f0) (idx : x.regs[12] = forkOff c.val)
    (src : x.regs[3] = entryAddr p) (ax : x.regs[0] = pid.setWidth 64)
    (pre : InheritSource x.ram p c) (nz : pid ≠ 0) :
    AvoidCert (ForkTame.PSet c) Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped 10 x
      (Inherited x p c pid) := by
  have a692 : forkOff c.val + 0x20d4c4#64 = fieldAddr c 692 := ProcRecovery.fork_field c 692
  have a696 : forkOff c.val + 0x20d4c8#64 = fieldAddr c 696 := ProcRecovery.fork_field c 696
  have a700 : forkOff c.val + 0x20d4cc#64 = fieldAddr c 700 := ProcRecovery.fork_field c 700
  have a704 : forkOff c.val + 0x20d4d0#64 = fieldAddr c 704 := ProcRecovery.fork_field c 704
  have a708 : forkOff c.val + 0x20d4d4#64 = fieldAddr c 708 := ProcRecovery.fork_field c 708
  have a712 : forkOff c.val + 0x20d4d8#64 = fieldAddr c 712 := ProcRecovery.fork_field c 712
  apply AvoidCert.atPc pc
  tame_step ip2014f0 with [idx,a692,ax]
  · exact proc_write c (off := 692) (n := 4) (by decide)
  · exact ForkTame.identStore c 692 (by decide) _
  tame_step ip2014f8 with [src]
  · exact proc_input p (off := 692) (n := 4) (by decide)
  tame_step ip2014fe with [idx,a696]
  · exact proc_write c (off := 696) (n := 4) (by decide)
  · exact ForkTame.identStore c 696 (by decide) _
  tame_step ip201506 with [src]
  · exact proc_input p (off := 700) (n := 4) (by decide)
  tame_step ip20150c with [idx,a700]
  · exact proc_write c (off := 700) (n := 4) (by decide)
  · exact ForkTame.identStore c 700 (by decide) _
  tame_step ip201514 with [idx,a704]
  · exact proc_write c (off := 704) (n := 4) (by decide)
  · exact ForkTame.identStore c 704 (by decide) _
  tame_step ip201520 with [src]
  · exact proc_input p (off := 708) (n := 4) (by decide)
  tame_step ip201526 with [idx,a708]
  · exact proc_write c (off := 708) (n := 4) (by decide)
  · exact ForkTame.identStore c 708 (by decide) _
  tame_step ip20152e with [src]
  · exact proc_input p (off := 712) (n := 4) (by decide)
  tame_step ip201534 with [idx,a712]
  · exact proc_write c (off := 712) (n := 4) (by decide)
  · exact ForkTame.identStore c 712 (by decide) _
  apply AvoidCert.done
  obtain ⟨prepared,ppid⟩ := pre.prepared nz
  refine ⟨rfl,?_,rfl,prepared,ppid⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]
end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192

def PAlloc (p : Addr) : Prop := ForkSet p ∧ ¬ Window 0x20d1f4 4 p

def KAlloc (p : Addr) : Prop := HighCert.ForkKT p ∧ ¬ Window 0x20d1f4 4 p

theorem pidStore (v : BitVec 32) : Avoids PAlloc (Write.store 0x20d1f4#64 v).journal := by
  refine .store (.store ?_ ?_) ?_ (by decide)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp ⟨_,no⟩
    exact no (by unfold Window at hp ⊢; simpa using hp)

theorem KAlloc.split {p : Addr} (h : KAlloc p) : PAlloc p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p := by
  obtain ⟨hk,hn⟩ := h
  rcases hk with hp | mac | flag
  · exact .inl ⟨hp,hn⟩
  · exact .inr (.inl mac)
  · exact .inr (.inr flag)

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem insideP (c : Fin 16) {a : Addr} {n : Nat} {v : BitVec n} (h : Inside (ChildN c) a (n/8)) :
    Avoids (PSet c) (Write.store a v).journal := by
  have hit : ∀ p b, (p,b) ∈ (Write.store a v).journal → ChildN c p := by
    intro p b mem
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    have := h.1
    exact h.2.2 _ (by rw [addr_sum _ _ (by omega)]; omega) (by rw [addr_sum _ _ (by omega)]; omega)
  have low : ∀ p, ChildN c p → p.toNat < 0x212960 := by
    intro p hp
    rcases hp with hp | hp | hp <;> (try unfold Window at hp) <;> omega
  refine ⟨fun p b mem => ⟨fun m => ?_,fun f => ?_⟩,fun p b mem ⟨_,no⟩ => no (hit p b mem)⟩
  · have := low p (hit p b mem)
    unfold Window at m
    omega
  · have := low p (hit p b mem)
    unfold Window at f
    omega

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace FsRecovery.Fork
open Kernel.Proofs.Direct.FsRecovery Kernel.Proofs.Direct.FsRecovery.Fork
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
variable {x y : View} {p c : Fin 16} {d : Fin 32}
local notation "lm" => KernelLinkMap.pinned

theorem fdChild (c : Fin 16) (d : Fin 32) : Inside (ForkTame.ChildN c) (fdAddr lm c d) 4 := by
  unfold Inside
  rw [descriptor_nat]
  have := c.isLt
  have := d.isLt
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl (by unfold Window; omega))⟩

theorem refChild (c : Fin 16) {j : Nat} (hj : j < 128) : Inside (ForkTame.ChildN c) (openFileAddr lm j) 4 := by
  unfold Inside
  rw [reference_nat hj]
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inr ⟨by omega,by omega⟩)⟩

theorem copyP (pc : x.pc = 0x20864e) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    AvoidCert (ForkTame.PSet c) Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped 2 x
      (Copied x p c d) := by
  have read : Inside Inputs (fdAddr lm p d) 4 := (slot p d).mono fun _ => Workspace.input
  have write := slot c d
  have writeC := fdChild c d
  rw [descriptor_addr] at read write writeC
  apply AvoidCert.atPc pc
  tame_step ip20864e with [src,index]
  · exact read
  tame_step ip208655 with [dst,index]
  · exact write
  · exact ForkTame.insideP c writeC
  apply AvoidCert.done
  refine ⟨rfl, ?_, ?_⟩
  · intro j hj free
    have ne : 1 ≠ j := fun h => free (by simp [h])
    simp [ne]
  · simp [Direct.FsRecovery.entry,descriptor_addr]

theorem clearP (pc : x.pc = 0x208630) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (dst : x.regs[7] = proc lm c) :
    AvoidCert (ForkTame.PSet c) Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped 1 x
      (fun y => y.pc = 0x20863b ∧ y.regs = x.regs ∧ y.ram = memStore x.ram (fdAddr lm c d) 0#32) := by
  apply AvoidCert.atPc pc
  tame_step ip208630 with [storeImm32,dst,index,slot_addr]
  · exact slot c d
  · exact ForkTame.insideP c (fdChild c d)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem incrementP (c : Fin 16) {j : Nat} (hj : j < 128) (pc : x.pc = 0x20866f)
    (rcx : x.regs[1] = BitVec.ofNat 64 (3*j)) :
    AvoidCert (ForkTame.PSet c) Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped 2 x
      (fun y => y.pc = 0x20863b ∧ y.regs = x.regs ∧
        y.ram = Kernel.Proofs.Direct.FsRecovery.bump x.ram (j+1)) := by
  apply AvoidCert.atPc pc
  tame_step ip20866f with [incMem32,rcx,ref_addr]
  · exact ref_slot j hj
  · exact ForkTame.insideP c (refChild c hj)
  refine AvoidCert.jump (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip208676 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20863b (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  simp [Kernel.Proofs.Direct.FsRecovery.bump]

end FsRecovery.Fork
end Kernel.Proofs.Direct.SlotModel
