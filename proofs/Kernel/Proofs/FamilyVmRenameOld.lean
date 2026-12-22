import Kernel.Proofs.FamilyVmRenameEnter
import Kernel.Proofs.FamilyPathsResolveLinkedPlan
import Kernel.Proofs.FamilyPathsMkdirTests

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.PhysicalJournal (above)
open Kernel.Proofs.KernelObjects.Ramfs (inoParent)
open Paths (pathScratch PathReturn)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m n : Ram} {u x y z : View} {d o : Addr}

theorem testJne (af : Bool) (v : Addr) : condHolds 5 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem Saved.frame (s : Saved rs m) (f : Frame (Window 0x123fef0 40) m n) :
    Saved rs n := by
  have word (a : Addr) (lo : 0x123fef0 ≤ a.toNat) (hi : a.toNat+8 ≤ 0x123ff18) :
      memLoad n a 64 = memLoad m a 64 :=
    f.load ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  constructor
  all_goals rw [word _ (by decide) (by decide)]
  all_goals first
    | exact s.bp | exact s.r15 | exact s.r14 | exact s.r12 | exact s.bx

structure Out (d o : Addr) (m : Ram) : Prop where
  dir : (memLoad m d 32).toNat < 256
  ino : (memLoad m o 32).toNat < 256 ∨ memLoad m o 32 = 0xffffffff
  link : memLoad m o 32 ≠ 0xffffffff → inoParent m (memLoad m o 32).toNat = memLoad m d 32

theorem Out.ofSuccess (h : Resolve.Linked.Success y m) (dir : y.regs[1] = d)
    (ino : y.regs[8] = o) : Out d o m := by
  have ok := h.1
  have link := h.2
  subst dir
  subst ino
  exact ⟨ok.dir,ok.ino,link⟩

theorem Out.frame (h : Out d o m) (fd : memLoad n d 32 = memLoad m d 32)
    (fo : memLoad n o 32 = memLoad m o 32) (fi : Frame Resolve.Inodes m n) : Out d o n := by
  refine ⟨by rw [fd]; exact h.dir,by rw [fo]; exact h.ino,fun ne => ?_⟩
  rw [fo] at ne ⊢
  rw [fd,Resolve.inodes_parent fi (h.ino.resolve_right ne)]
  exact h.link ne

structure OldResolved (i : Fin 16) (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x204ae6
  sp : z.regs[4] = 0x123fee0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = entryAddr i
  new : z.regs[14] = rs[2]
  r12 : z.regs[12] = rs[12]
  r15 : z.regs[15] = rs[15]
  saved : Saved rs z.ram
  ret : memLoad z.ram 0x123ff18 64 = 0x200cae
  nonblocking : z.regs[0] ≠ 0x4000000000000000
  frame : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram
  success : z.regs[0] = 0 → Out 0x123fee0 0x123fee4 z.ram

theorem OldCall.outputs (c : OldCall i rs m x) (mt : Matches x y) :
    Resolve.Outputs y 0x123fe20 := by
  constructor <;> simp only [mt.regs,c.dir,c.ino] <;> decide

theorem OldCall.fetch (c : OldCall i rs m x) (mt : Matches x y) :
    memLoad y.ram 0x123fed8 64 = 0x204ae6 := by
  refine (mt.mem.load (n := 64) ?_).trans c.ret
  slot_guard []

theorem OldCall.resolved (c : OldCall i rs m x) (mt : Matches x y)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (post : Resolve.Linked.Post y 0x123fe20 0x204ae6 z) : OldResolved i rs m z := by
  have preserved : Frame (fun p => Inputs p ∧ 0x123fef0 ≤ p.toNat) x.ram z.ram := by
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
    by rw [post.r14,mt.regs,c.new],by rw [post.r12,mt.regs,c.r12],
    by rw [post.r15,mt.regs,c.r15],c.saved.frame (preserved.mono ?_),?_,post.nonblocking,fr,?_⟩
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
    exact Out.ofSuccess (post.success ok) (by rw [mt.regs,c.dir]) (by rw [mt.regs,c.ino])

theorem renameReturn (pc : x.pc = 0x204b0e) (sp : x.regs[4] = 0x123fee0)
    (saved : Saved rs x.ram) (word : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Registry.PC.PhysicalJournal.Cert 7 x (PathReturn rs x.regs[0] x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b0e rfl unchanged rfl) with [sp]
  jstep (markOther _ _ ip204b12 rfl unchanged rfl) with [sp]
  · slot_guard [sp]
  jstep (markOther _ _ ip204b13 rfl unchanged rfl) with [sp]
  · slot_guard [sp]
  jstep (markOther _ _ ip204b15 rfl unchanged rfl) with [sp]
  · slot_guard [sp]
  jstep (markOther _ _ ip204b17 rfl unchanged rfl) with [sp]
  · slot_guard [sp]
  jstep (markOther _ _ ip204b19 rfl unchanged rfl) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (markOther _ _ ip204b1a rfl unchanged rfl) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,rfl⟩
  · simp [saved.bx]
  · simp [saved.r15]

theorem oldTest (pc : x.pc = 0x204ae6) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[0] = 0 then 0x204aeb else 0x204b0e) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204ae6 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip204ae9 rfl unchanged rfl) 0x204b0e 0x204aeb
    (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,testJne,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

structure NewArgs (i : Fin 16) (rs : Regs) (n : Ram) (v : View) : Prop where
  pc : v.pc = 0x204b04
  sp : v.regs[4] = 0x123fee0
  bp : v.regs[5] = 0x123ff10
  proc : v.regs[7] = entryAddr i
  bx : v.regs[3] = entryAddr i
  new : v.regs[14] = rs[2]
  user : v.regs[6] = rs[2]
  dir : v.regs[1] = 0x123fee8
  ino : v.regs[8] = 0x123feec
  path : v.regs[2] = 0x629440
  name : v.regs[9] = 0x629540
  r12 : v.regs[12] = rs[12]
  r15 : v.regs[15] = rs[15]
  ram : v.ram = n

theorem newArgs (pc : x.pc = 0x204aeb) (sp : x.regs[4] = 0x123fee0) (bp : x.regs[5] = 0x123ff10)
    (bx : x.regs[3] = entryAddr i) (new : x.regs[14] = rs[2]) (r12 : x.regs[12] = rs[12])
    (r15 : x.regs[15] = rs[15]) :
    Registry.PC.PhysicalJournal.Cert 6 x (NewArgs i rs x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204aeb rfl unchanged rfl) with [bp]
  jstep (markOther _ _ ip204aef rfl unchanged rfl) with [bp]
  jstep (markOther _ _ ip204af3 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204af8 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204afe rfl unchanged rfl) with []
  jstep (markOther _ _ ip204b01 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [sp,bp,bx,new,r12,r15]

structure NewCall (i : Fin 16) (rs : Regs) (n : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123fed8
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = entryAddr i
  bx : y.regs[3] = entryAddr i
  new : y.regs[14] = rs[2]
  user : y.regs[6] = rs[2]
  dir : y.regs[1] = 0x123fee8
  ino : y.regs[8] = 0x123feec
  path : y.regs[2] = 0x629440
  name : y.regs[9] = 0x629540
  r12 : y.regs[12] = rs[12]
  r15 : y.regs[15] = rs[15]
  ret : memLoad y.ram 0x123fed8#64 64 = 0x204b09#64
  frame : Frame (fun p => ¬ Window 0x123fed8 8 p) n y.ram

theorem callNew {v : View} (h : NewArgs i rs n v) :
    Registry.PC.PhysicalJournal.Cert 1 v (NewCall i rs n) := by
  have sp8 : v.sp - 8 = 0x123fed8#64 := by simp [View.sp,View.reg,h.sp]
  refine AvoidCert.call (markOther _ _ ip204b04 rfl unchanged rfl)
    0x203f10 0x204b09 (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  rw [sp8]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp [View.put,h.bp,h.proc,h.bx,h.new,h.user,h.dir,h.ino,h.path,h.name,
    h.r12,h.r15]; done)
  · exact read_back (k := 64) _ _ _ (by decide) (by decide)
  rw [← h.ram]
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · simp only [BitVec.reduceToNat]; omega
  · intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩

theorem NewCall.outputs (c : NewCall i rs n x) (mt : Matches x y) :
    Resolve.Outputs y 0x123fe20 := by
  constructor <;> simp only [mt.regs,c.dir,c.ino] <;> decide

theorem NewCall.fetch (c : NewCall i rs n x) (mt : Matches x y) :
    memLoad y.ram 0x123fed8 64 = 0x204b09 := by
  refine (mt.mem.load (n := 64) ?_).trans c.ret
  slot_guard []

structure Resolved (i : Fin 16) (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x204b09
  sp : z.regs[4] = 0x123fee0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = entryAddr i
  new : z.regs[14] = rs[2]
  r12 : z.regs[12] = rs[12]
  r15 : z.regs[15] = rs[15]
  saved : Saved rs z.ram
  ret : memLoad z.ram 0x123ff18 64 = 0x200cae
  nonblocking : z.regs[0] ≠ 0x4000000000000000
  frame : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram
  old : Out 0x123fee0 0x123fee4 z.ram
  success : z.regs[0] = 0 → Out 0x123fee8 0x123feec z.ram

theorem NewCall.resolved (h : OldResolved i rs m u) (ok : u.regs[0] = 0)
    (c : NewCall i rs u.ram x) (mt : Matches x y)
    (post : Resolve.Linked.Post y 0x123fe20 0x204b09 z) : Resolved i rs m z := by
  have away (P : Addr → Prop) (hp : ∀ p, P p → Inputs p ∧ ¬ Window 0x123fe20 0xc0 p ∧
      ¬ Window 0x123fee8 8 p ∧ ¬ Window 0x629440 0x13d p) : Frame P u.ram z.ram := by
    refine (c.frame.mono ?_).trans ((mt.mem.mono fun p q => (hp p q).1).trans (post.frame.mono ?_))
    · intro p q w
      have ns := (hp p q).2.1
      unfold Window at w ns
      omega
    · intro p q
      obtain ⟨_,ns,nw,nb⟩ := hp p q
      unfold Window at ns nw nb
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [mt.regs,c.path,c.name,c.dir,c.ino]
      unfold Window
      simp only [BitVec.reduceToNat]
      omega
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram := by
    refine h.frame.trans (away _ fun p q => ⟨q.1,?_,?_,?_⟩)
    all_goals have outside := q.2
    all_goals unfold pathScratch Window at outside
    all_goals unfold Window
    all_goals omega
  have words : Frame (fun p => Window 0x123fee0 8 p ∨ Resolve.Inodes p) u.ram z.ram := by
    refine away _ fun p q => ?_
    rcases q with q | q
    · unfold Window at q
      exact ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),by unfold Window; omega,
        by unfold Window; omega,by unfold Window; omega⟩
    · unfold Resolve.Inodes Window at q
      exact ⟨Workspace.input (.inl ⟨by omega,by omega⟩),by unfold Window; omega,
        by unfold Window; omega,by unfold Window; omega⟩
  have word (a : Addr) (lo : 0x123fee0 ≤ a.toNat) (hi : a.toNat+4 ≤ 0x123fee8) :
      memLoad z.ram a 32 = memLoad u.ram a 32 :=
    words.load ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  have upper : Frame (fun p => Inputs p ∧ 0x123fef0 ≤ p.toNat) u.ram z.ram := by
    refine away _ fun p q => ⟨q.1,?_,?_,?_⟩
    all_goals have := q.2
    all_goals unfold Window
    all_goals omega
  refine ⟨post.pc,post.sp,by rw [post.bp,mt.regs,c.bp],by rw [post.bx,mt.regs,c.bx],
    by rw [post.r14,mt.regs,c.new],by rw [post.r12,mt.regs,c.r12],
    by rw [post.r15,mt.regs,c.r15],h.saved.frame (upper.mono ?_),?_,post.nonblocking,fr,
    (h.success ok).frame (word _ (by decide) (by decide)) (word _ (by decide) (by decide))
      (words.mono fun _ => .inr),?_⟩
  · intro p hp
    unfold Window at hp
    exact ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),hp.1⟩
  · refine (upper.load (n := 64) ?_).trans h.ret
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),by omega⟩
  · intro ok
    exact Out.ofSuccess (post.success ok) (by rw [mt.regs,c.dir]) (by rw [mt.regs,c.ino])

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
