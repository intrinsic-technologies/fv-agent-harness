import Kernel.Proofs.NicAdminMacWriteFile
import Kernel.Proofs.DwordCompareWriteChange
import Kernel.Proofs.DwordCompareWritePlan

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read DwordCompare.Write.checkWritten
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack storeOK)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret v : Addr} {x y z : View} {k : Fin 128} {m : Ram}

theorem advanceP (pc : x.pc = 0x202843) (ptr : x.regs[14] = ofileAddr k.val) :
    HighCert.ATrackTP w C ParkKeep D J 2 x (AtExit x k (advanceRam x k)) := by
  apply HighCert.ATrackTP.atPc pc
  refine HighCert.ATrackTP.issue ip202843 rfl ?_ ?_
    (StackCopy.tame_auto ip202843 rfl StackCopy.mxField_rfl) (fun _ => ?_)
  · direct_regs [addReg64,Direct.Form.add_value,ptr]
    exact (row k).sub 16 8 (by decide)
  · intro sample
    direct_regs [addReg64,Direct.Form.add_value,ptr]
    exact storeOK (ofile_away k)
  try direct_regs [addReg64,Direct.Form.add_value,ptr]
  refine PrepCopy.Pipe.tameJumpP ip202847
    (StackCopy.tame_auto ip202847 rfl StackCopy.mxField_rfl) 0x2028b9 (by decide) (by decide) rfl
    (.done ?_)
  exact ⟨rfl,rfl,rfl,offsetFrame k _ _,memStore_isSome _ _ _⟩

theorem checkResultP (pc : z.pc = 0x20283e) (ptr : z.regs[14] = ofileAddr k.val)
    (ax : z.regs[0] = v) (ram : z.ram = m) (pos : position m k = filePos x.ram k) :
    HighCert.ATrackTP w C ParkKeep D J (checkCost v) z (AtExit z k (fileResult x k v m)) := by
  have test := HighCert.ATrackTP.ofStack (w := w) (C := C) (D := D) (J := J)
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.checkWritten pc) park_kstack
  rw [ax] at test
  unfold checkCost fileResult
  by_cases skip : noAdvance v = true
  · rw [ite_eq_left skip] at test
    rw [ite_eq_left skip,ite_eq_left skip]
    refine test.weaken ?_
    intro u q
    exact ⟨q.pc,q.regs,q.ram.trans ram,by rw [q.ram]; exact Frame.refl _,
      by rw [q.ram]; exact fun _ => id⟩
  rw [ite_eq_right skip] at test
  rw [ite_eq_right skip,ite_eq_right skip]
  refine test.bind (k := 2) ?_
  intro u b
  refine (advanceP (k := k) b.pc (by rw [b.regs,ptr])).weaken ?_
  intro t a
  refine ⟨a.pc,a.regs.trans b.regs,?_,?_,?_⟩
  · rw [a.ram,advanceRam,b.regs,b.ram,ram,pos,ax]
  · rw [← b.ram]; exact a.frame
  · rw [← b.ram]; exact a.present

theorem FileEntry.finishP (h : FileEntry x i s ret k y) (call : Caller i (s+80) ret x)
    (q : ColdGuardWrite.Returned y (s-64) v m z)
    (fr : Frame (retained s k) y.ram m)
    (keep : ∀ p, (peek y.ram p).isSome → (peek m p).isSome) :
    HighCert.ATrackTP w C ParkKeep D J (checkCost v+4) z (FileDone x s ret k v m) := by
  have ptr := (q.regs 14 (by decide) (by decide)).trans h.ptr
  have pos := h.positionReturn fr
  refine (checkResultP (x := x) (k := k) q.pc ptr q.ax q.ram pos).bind ?_
  intro u a
  have held := h.afterReturn call q fr keep a
  refine (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Carried.finish held call a.pc
      (by rw [a.regs,q.ax] : u.regs[0] = v)) park_kstack).weaken ?_
  rintro t ⟨out,eq⟩
  refine ⟨out,eq.trans a.ram,?_,?_,?_⟩
  · rw [eq,← q.ram]; exact a.frame
  · rw [eq,a.ram,fileResult,finalPos]
    split
    · exact pos
    exact positionSet _ _ _
  rw [eq,← q.ram]
  exact a.present

theorem FileEntry.finishExitP (h : FileEntry x i s ret k y) (src : Source w i s ret x)
    (reg : Regular x i k) (q : ColdGuardWrite.Exit w y (s-64) (fileIndex x k) v z) :
    HighCert.ATrackTP w C ParkKeep D J (checkCost v+4) z (Written w x i s ret k v) := by
  have st := src.area.deep src.deep
  obtain ⟨tables,same⟩ := changeTables (h.tables src) st reg.bound reg.dir q.toChanged q.state
  have fr := exitRetained (k := k) src reg.bound q.toChanged
  apply (h.finishP src.call q.returned fr q.keep).weaken
  intro u a
  refine ⟨reg,a.out,a.pos,?_,a.tables tables,
    channelsTrans (channelsTrans (h.channels src.area) same) a.channels⟩
  exact (h.frame.mono fun _ hp => hp.1).trans
    ((q.frame.mono fun _ hp => hp.2).trans (a.frame.mono fun _ hp => hp.1.2))

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
