import Kernel.Proofs.FsSyscallOpenName
import Kernel.Proofs.FsSyscallOpenInode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m r n : Ram} {x : View} {i : Nat} {b3 b12 b13 b14 b15 b5 : Addr}
  {P : Addr → Prop}

structure OpenSaved (m : Ram) (b3 b12 b13 b14 b15 b5 : Addr) : Prop where
  bx : memLoad m 0x123fe98#64 64 = b3
  r12 : memLoad m 0x123fea0#64 64 = b12
  r13 : memLoad m 0x123fea8#64 64 = b13
  r14 : memLoad m 0x123feb0#64 64 = b14
  r15 : memLoad m 0x123feb8#64 64 = b15
  bp : memLoad m 0x123fec0#64 64 = b5
  ret : memLoad m 0x123fec8#64 64 = 0x203dca#64

theorem enterRam_saved (x : View) :
    OpenSaved (enterRam x) x.regs[3] x.regs[2] x.regs[13] x.regs[14] x.regs[15] x.regs[5] := by
  constructor <;> unfold enterRam spillRam pushRam
  all_goals
    simp (disch := (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [word64_at,read_past]

theorem OpenSaved.frame (w : OpenSaved m b3 b12 b13 b14 b15 b5) (fr : Frame P m r)
    (inside : ∀ p : Addr, 0x123fe98 ≤ p.toNat → p.toNat < 0x123fed0 → P p) :
    OpenSaved r b3 b12 b13 b14 b15 b5 := by
  have get : ∀ a : Addr, 0x123fe98 ≤ a.toNat → a.toNat + 8 ≤ 0x123fed0 →
      memLoad r a 64 = memLoad m a 64 := fun a lo hi =>
    fr.load ⟨by omega,by omega,fun p l u => inside p (by omega) (by omega)⟩
  exact ⟨(get _ (by decide) (by decide)).trans w.bx,(get _ (by decide) (by decide)).trans w.r12,
    (get _ (by decide) (by decide)).trans w.r13,(get _ (by decide) (by decide)).trans w.r14,
    (get _ (by decide) (by decide)).trans w.r15,(get _ (by decide) (by decide)).trans w.bp,
    (get _ (by decide) (by decide)).trans w.ret⟩

theorem OpenCleared.keepSaved (h : OpenCleared m i x) (hi : i < 256)
    (w : OpenSaved m b3 b12 b13 b14 b15 b5) : OpenSaved x.ram b3 b12 b13 b14 b15 b5 := by
  have bounds := inodeAddr_bounds hi
  have gi : Inside Inputs 0x123fe98#64 56 := by slot_guard []
  refine w.frame h.frame fun p lo hi' => ⟨gi.2.2 p (by simpa using lo) (by simpa using hi'),?_,?_⟩
  all_goals
    unfold Window
    omega

theorem headSaved (hi : i < 256) (w : OpenSaved r b3 b12 b13 b14 b15 b5) :
    OpenSaved (openHeadRam r i) b3 b12 b13 b14 b15 b5 := by
  have bounds := inodeAddr_bounds hi
  obtain ⟨w1,w2,w3,w4,w5,w6,w7⟩ := w
  constructor <;> unfold openHeadRam openIdRam
  all_goals
    simp (disch := (unfold Separate; simp only [BitVec.toNat_add,BitVec.reduceToNat]; omega)) only
      [read_past,Paths.nextInode]
  all_goals first
    | exact w1 | exact w2 | exact w3 | exact w4 | exact w5 | exact w6 | exact w7

theorem nameSaved (hi : i < 256) (w : OpenSaved r b3 b12 b13 b14 b15 b5)
    (fr : Frame (Paths.nameOutside i) r n) : OpenSaved n b3 b12 b13 b14 b15 b5 := by
  have bounds := inodeAddr_bounds hi
  refine w.frame fr fun p lo hi' => ?_
  unfold Paths.nameOutside Window
  omega

theorem OpenWriting.retMove (h : OpenWriting n i x) (pc : x.pc = 0x203c35) :
    PhysicalJournal.Cert 1 x (fun y => y.pc = 0x203c38 ∧ y.regs[0] = bump i ∧
      OpenWriting n i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c35 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp [h.idx],?_,?_,?_,?_,?_,?_,?_,h.ram⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem inodeReturnA (pc : x.pc = 0x203c5b) (sp : x.regs[4] = 0x123fe80)
    (w : OpenSaved x.ram b3 b12 b13 b14 b15 b5) :
    PhysicalJournal.Cert 8 x (fun y => y.pc = 0x203dca ∧ y.regs[4] = 0x123fed0 ∧
      y.regs[3] = b3 ∧ y.regs[12] = b12 ∧ y.regs[13] = b13 ∧ y.regs[14] = b14 ∧
      y.regs[15] = b15 ∧ y.regs[5] = b5 ∧ KeepsRegs [3,4,5,12,13,14,15] x.regs y.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c5b rfl unchanged rfl) with [sp,Direct.Form.add_value]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c5f rfl unchanged rfl) with []
  · slot_guard []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c60 rfl unchanged rfl) with []
  · slot_guard []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c62 rfl unchanged rfl) with []
  · slot_guard []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c64 rfl unchanged rfl) with []
  · slot_guard []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c66 rfl unchanged rfl) with []
  · slot_guard []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c68 rfl unchanged rfl) with []
  · slot_guard []
  refine AvoidCert.retTo (markOther _ _ FsRun.OpenAlloc.ip203c69 rfl unchanged rfl) 0x203dca
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact w.ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?keep,rfl⟩
  case keep =>
    intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (3:Nat) ≠ j by omega),
      eq_false (show (4:Nat) ≠ j by omega),eq_false (show (5:Nat) ≠ j by omega),
      eq_false (show (12:Nat) ≠ j by omega),eq_false (show (13:Nat) ≠ j by omega),
      eq_false (show (14:Nat) ≠ j by omega),eq_false (show (15:Nat) ≠ j by omega),↓reduceIte]
  all_goals try simp
  all_goals first
    | exact w.bx | exact w.bp | exact w.r12 | exact w.r13 | exact w.r14 | exact w.r15

theorem OpenNamed.ret (h : OpenNamed n i x) (w : OpenSaved n b3 b12 b13 b14 b15 b5) :
    PhysicalJournal.Cert (1+(2+8)) x (fun y => y.pc = 0x203dca ∧ y.regs[0] = bump i ∧
      y.regs[4] = 0x123fed0 ∧ y.regs[3] = b3 ∧ y.regs[12] = b12 ∧ y.regs[13] = b13 ∧
      y.regs[14] = b14 ∧ y.regs[15] = b15 ∧ y.regs[5] = b5 ∧ y.ram = n) := by
  obtain ⟨pc,h⟩ := h
  refine AvoidCert.bind (n := 1) (k := 2+8) (h.retMove pc) ?_
  rintro y ⟨yp,ya,hy⟩
  refine AvoidCert.bind (n := 2) (k := 8) (scanAfterA (K := Widen Journal.kept) yp) ?_
  rintro z ⟨zp,zr,zm⟩
  have zp' : z.pc = 0x203c5b := by rw [zp,hy.id]; rfl
  have zs : z.regs[4] = 0x123fe80 := by rw [zr]; exact hy.sp
  have zw : OpenSaved z.ram b3 b12 b13 b14 b15 b5 := by rw [zm,hy.ram]; exact w
  refine (inodeReturnA zp' zs zw).weaken ?_
  rintro v ⟨vp,vs,v3,v12,v13,v14,v15,v5,vk,vm⟩
  refine ⟨vp,?_,vs,v3,v12,v13,v14,v15,v5,by rw [vm,zm,hy.ram]⟩
  rw [vk 0 (by decide) (by decide),zr,ya]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
