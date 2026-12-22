import Kernel.Proofs.FamilyPathsMkdirEnter

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m n : Ram} {x y z : View}

theorem Saved.frame (s : Saved rs m) (f : Frame (Window 0x123fee8 48) m n) :
    Saved rs n := by
  have word (a : Addr) (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat+8 ≤ 0x123ff18) :
      memLoad n a 64 = memLoad m a 64 :=
    f.load ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  constructor
  all_goals rw [word _ (by decide) (by decide)]
  all_goals first
    | exact s.bp | exact s.r15 | exact s.r14 | exact s.r13 | exact s.r12 | exact s.bx

def pathScratch (p : Addr) : Prop :=
  Window 0x1220000 0x1ff18 p ∨ Window 0x629300 0x280 p

structure MkdirResolved (i : Fin 16) (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x204628
  sp : z.regs[4] = 0x123fec0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = entryAddr i
  mode : z.regs[14] = rs[2]
  saved : Saved rs z.ram
  ret : memLoad z.ram 0x123ff18 64 = 0x200cae
  nonblocking : z.regs[0] ≠ 0x4000000000000000
  frame : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram
  success : z.regs[0] = 0 → (memLoad z.ram 0x123fedc 32).toNat < 256

theorem MkdirCall.outputs (c : MkdirCall i rs m x) (mt : Matches x y) :
    Resolve.Outputs y 0x123fe00 := by
  constructor <;> simp only [mt.regs,c.dir,c.ino] <;> decide

theorem MkdirCall.fetch (c : MkdirCall i rs m x) (mt : Matches x y) :
    memLoad y.ram 0x123feb8 64 = 0x204628 := by
  refine (mt.mem.load (n := 64) ?_).trans c.ret
  slot_guard []

theorem MkdirCall.resolved (c : MkdirCall i rs m x) (mt : Matches x y)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (post : Resolve.Post y 0x123fe00 0x204628 z) : MkdirResolved i rs m z := by
  have preserved : Frame (fun p => Inputs p ∧ 0x123fee8 ≤ p.toNat) x.ram z.ram := by
    refine (mt.mem.mono fun _ h => h.1).trans (post.frame.mono ?_)
    intro p hp
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [mt.regs,c.path,c.name,c.dir,c.ino]
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram := by
    refine (c.frame.mono ?_).trans ((mt.mem.mono fun _ h => h.1).trans (post.frame.mono ?_))
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Window
      omega
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [mt.regs,c.path,c.name,c.dir,c.ino]
      unfold Window
      simp only [BitVec.reduceToNat]
      omega
  refine ⟨post.pc,post.sp,by rw [post.bp,mt.regs,c.bp],by rw [post.bx,mt.regs,c.bx],
    by rw [post.r14,mt.regs,c.mode],c.saved.frame (preserved.mono ?_),?_,post.nonblocking,fr,?_⟩
  · intro p hp
    unfold Window at hp
    exact ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),hp.1⟩
  · refine (fr.load (n := 64) ?_).trans word
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),?_⟩
    unfold pathScratch Window
    omega
  · intro ok
    have dir := (post.success ok).dir
    rw [mt.regs,c.dir] at dir
    exact dir

structure PathReturn (rs : Regs) (r : Addr) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = r
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]
  ram : z.ram = m

theorem mkdirReturn (pc : x.pc = 0x20462d) (sp : x.regs[4] = 0x123fec0)
    (saved : Saved rs x.ram) (word : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Registry.PC.Journal.Cert 8 x (PathReturn rs x.regs[0] x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip20462d rfl unchanged) with [sp]
  jstep (mark _ _ ip204631 rfl unchanged) with [sp]
  · slot_guard [sp]
  jstep (mark _ _ ip204632 rfl unchanged) with [sp]
  · slot_guard [sp]
  jstep (mark _ _ ip204634 rfl unchanged) with [sp]
  · slot_guard [sp]
  jstep (mark _ _ ip204636 rfl unchanged) with [sp]
  · slot_guard [sp]
  jstep (mark _ _ ip204638 rfl unchanged) with [sp]
  · slot_guard [sp]
  jstep (mark _ _ ip20463a rfl unchanged) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (mark _ _ ip20463b rfl unchanged) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,rfl⟩
  · simp [saved.bx]
  · simp [saved.r15]

theorem mkdirTest (pc : x.pc = 0x204628) :
    Registry.PC.Journal.Cert 2 x (fun y =>
      y.pc = (if x.regs[0] = 0 then 0x204644 else 0x20462d) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip204628 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip20462b rfl unchanged) 0x204644 0x20462d
    (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
  rfl

theorem mkdirExists (pc : x.pc = 0x204644) (bp : x.regs[5] = 0x123ff10) :
    Registry.PC.Journal.Cert 3 x (fun y =>
      y.pc = (if memLoad x.ram 0x123fee0 32 = 0xffffffff then 0x204651 else 0x20462d) ∧
      y.regs[0] = 0xffffffffffffffef ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip204644 rfl unchanged) with [Direct.Form.cmpMem32Imm8,ProcessRun.cmpDword,bp]
  · slot_guard [bp]
  jstep (mark _ _ ip204648 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip20464f rfl unchanged) 0x20462d 0x204651
    (by decide) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
    rfl
  · intro j hj free
    have ne : 0 ≠ j := fun e => free (by simp [e])
    simp [ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
