import Kernel.Proofs.RoleLoaderClear
import Kernel.Proofs.RoleLoaderPublishSites
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.RegistryLoading

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def runnable (r : Role) (m : Ram) :=
  memStore m (proc r.slot + 688) 1#32

def withId (r : Role) (m : Ram) (pid : BitVec 32) :=
  let m := memStore m (proc r.slot + 692) pid
  let m := memStore m (proc r.slot + 700) (r.uid.setWidth 32)
  memStore m (proc r.slot + 704) (r.net.setWidth 32)

def allocated (r : Role) (m : Ram) :=
  let n := runnable r m
  let pid := memLoad n 0x20d1f4 32
  withId r (memStore n 0x20d1f4 (pid + 1)) pid

def published (r : Role) (m : Ram) :=
  setFields m r.slot (r.uid.setWidth 32) (r.net.setWidth 32)
    (r.fs.setWidth 32) (r.fs.setWidth 32)

structure Publication (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x200e60
  sp : y.regs[4] = 0x123ff60
  regs : InitRegs r y
  ram : y.ram = published r x.ram

variable {r : Role} {x y z t : View} {m n : Ram}

theorem field688 (i : Fin 16) :
    bump (912*i.val) + 0x20d4c0#64 = proc i + 688#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field692 (i : Fin 16) :
    bump (912*i.val) + 0x20d4c4#64 = proc i + 692#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field700 (i : Fin 16) :
    bump (912*i.val) + 0x20d4cc#64 = proc i + 700#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field704 (i : Fin 16) :
    bump (912*i.val) + 0x20d4d0#64 = proc i + 704#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field708 (i : Fin 16) :
    bump (912*i.val) + 0x20d4d4#64 = proc i + 708#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field712 (i : Fin 16) :
    bump (912*i.val) + 0x20d4d8#64 = proc i + 712#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field724 (i : Fin 16) :
    bump (912*i.val) + 0x20d4e4#64 = proc i + 724#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem field728 (i : Fin 16) :
    bump (912*i.val) + 0x20d4e8#64 = proc i + 728#64 := by
  rw [← proc_pointer,BitVec.add_assoc] <;> rfl

theorem InitRegs.kept (h : InitRegs r x) (reg : KeepsRegs [0,1] x.regs y.regs) :
    InitRegs r y :=
  ⟨(reg 5 (by decide) (by decide)).trans h.bp,(reg 3 (by decide) (by decide)).trans h.bx,
    (reg 15 (by decide) (by decide)).trans h.offset,(reg 14 (by decide) (by decide)).trans h.slot,
    (reg 13 (by decide) (by decide)).trans h.uid,(reg 12 (by decide) (by decide)).trans h.net⟩

theorem put_runnable (pc : x.pc = 0x200e1d) (reg : InitRegs r x) :
    Cert 1 x (fun y => y.pc = 0x200e28 ∧ y.regs = x.regs ∧ y.ram = runnable r x.ram) := by
  apply Cert.atPc pc
  extra_step ip200e1d with [reg.offset,field688]
  · exact (proc_inside _).sub 688 4 (by decide)
  exact .done ⟨rfl,rfl,rfl⟩

theorem put_id (pc : x.pc = 0x200e37) (reg : InitRegs r x) :
    Cert 3 x (fun y => y.pc = 0x200e4c ∧ y.regs = x.regs ∧
      y.ram = withId r x.ram (x.regs[0].setWidth 32)) := by
  apply Cert.atPc pc
  extra_step ip200e37 with [reg.offset,field692]
  · exact (proc_inside _).sub 692 4 (by decide)
  extra_step ip200e3e with [reg.offset,field700,reg.uid]
  · exact (proc_inside _).sub 700 4 (by decide)
  extra_step ip200e45 with [reg.offset,field704,reg.net]
  · exact (proc_inside _).sub 704 4 (by decide)
  exact .done ⟨rfl,rfl,rfl⟩

theorem allocate_id (pc : x.pc = 0x200e1d) (reg : InitRegs r x) :
    LoaderBoundary.Cert 7 x (fun y => y.pc = 0x200e4c ∧ KeepsRegs [0,1] x.regs y.regs ∧
      y.ram = allocated r x.ram) := by
  refine (LoaderBoundary.Cert.ofDirect (put_runnable pc reg)).bind (k := 6) fun u ready => ?_
  refine (LoaderBoundary.allocate ready.1).bind (k := 3) fun v pid => ?_
  have stable : KeepsRegs [0,1] x.regs v.regs := by
    rw [← ready.2.1]
    intro j hj exclude
    simp at exclude
    exact pid.rest j hj exclude.1 exclude.2
  apply (LoaderBoundary.Cert.ofDirect (put_id pid.pc (reg.kept (y := v) stable))).weaken
  rintro y ⟨ip,regs,mem⟩
  refine ⟨ip,by rw [regs]; exact stable,?_⟩
  rw [mem,pid.ax,pid.ram,ready.2.2]
  simp [allocated]

theorem keep_stack (i : Fin 16) (off : Nat) (fit : off + 4 ≤ 912) (v : BitVec 32)
    (f : Frame (Window 0x123ff60 8) m n) :
    Frame (Window 0x123ff60 8) m (memStore n (proc i + BitVec.ofNat 64 off) v) := by
  have base := proc_nat i
  have := addr_sum (proc i) off (by omega)
  refine Frame.afterWrite _ _ _ f (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem allocated_frame (r : Role) (m : Ram) : Frame (Window 0x123ff60 8) m (allocated r m) := by
  unfold allocated withId
  refine keep_stack _ 704 (by decide) _ ?_
  refine keep_stack _ 700 (by decide) _ ?_
  refine keep_stack _ 692 (by decide) _ ?_
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  · exact keep_stack _ 688 (by decide) _ (Frame.refl _)
  · intro p hp lo hi
    unfold Window at hp
    simp only [BitVec.reduceToNat] at lo
    simp only [BitVec.reduceToNat] at hi
    omega

theorem put_permissions (pc : x.pc = 0x200e4c) (reg : InitRegs r x)
    (fs : memLoad x.ram 0x123ff64#64 32 = r.fs.setWidth 32)
    (fork : memLoad x.ram 0x123ff60#64 32 = r.fs.setWidth 32) :
    Cert 4 x (fun y => y.pc = 0x200e60 ∧ KeepsRegs [0,1] x.regs y.regs ∧
      y.ram = memStore (memStore x.ram (proc r.slot + 708) (r.fs.setWidth 32))
        (proc r.slot + 712) (r.fs.setWidth 32)) := by
  have read : memLoad (memStore x.ram (proc r.slot + 708#64) (r.fs.setWidth 32))
      0x123ff60#64 32 = r.fs.setWidth 32 := by
    refine ((keep_stack r.slot 708 (by decide) _ (Frame.refl _)).load ?_).trans fork
    simp [Inside,Window]; intros; omega
  apply Cert.atPc pc
  direct_step ip200e4c
  · direct_guard [reg.bp]
  extra_step ip200e4f with [reg.bp,fs,reg.offset,field708]
  · exact (proc_inside _).sub 708 4 (by decide)
  direct_step ip200e56
  · direct_guard [reg.bp]
  extra_step ip200e59 with [reg.bp,read,reg.offset,field712]
  · exact (proc_inside _).sub 712 4 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj exclude
  simp at exclude
  simp (disch := omega)

theorem publish (h : Cleared r t x) : LoaderBoundary.Cert 11 x (Publication r x) := by
  refine (allocate_id h.pc h.regs).bind (k := 4) fun y alloc => ?_
  have f : Frame (Window 0x123ff60 8) x.ram y.ram := by
    rw [alloc.2.2]; exact allocated_frame _ _
  have fs : memLoad y.ram 0x123ff64#64 32 = r.fs.setWidth 32 := by
    refine (f.load ?_).trans h.fs
    simp [Inside,Window]; intros; omega
  have fork : memLoad y.ram 0x123ff60#64 32 = r.fs.setWidth 32 := by
    refine (f.load ?_).trans h.fork
    simp [Inside,Window]; intros; omega
  have regs := h.regs.kept (y := y) alloc.2.1
  apply (LoaderBoundary.Cert.ofDirect (put_permissions alloc.1 regs fs fork)).weaken
  rintro z ⟨ip,rest,mem⟩
  refine ⟨ip,?_,regs.kept rest,?_⟩
  · exact (rest 4 (by decide) (by decide)).trans
      ((alloc.2.1 4 (by decide) (by decide)).trans h.sp)
  · rw [mem,alloc.2.2]
    rfl

theorem Publication.loading (p : Publication r x y) (h : Cleared r t x)
    (old : Registry.Loading r.slot.val t.ram) : Registry.Loading (r.slot.val+1) y.ram := by
  have f : Frame (fun a => Registry.loadingBytes a ∧ ¬ Window (proc r.slot).toNat 912 a)
      t.ram x.ram := by
    refine h.frame.mono ?_
    intro a ha
    have := Registry.loading_bounds ha.1
    exact ⟨ha.2,by unfold Window; omega⟩
  rw [p.ram]
  cases r
  · exact Registry.Loading.advance .service old h.zero f
  · exact Registry.Loading.advance .tools old h.zero f
  · exact Registry.Loading.advance .core old h.zero f

theorem Publication.frame (p : Publication r x y) :
    Frame (Registry.outsideFields r.slot) x.ram y.ram := by
  rw [p.ram]
  exact Registry.setFields_frame _ _ _ _ _ _

end Kernel.Proofs.Direct.RoleLoader
