import Kernel.Proofs.WordCompareOpenOfileScan
import Kernel.Proofs.FsRecoverySlotInode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe OpenArgs
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoRefs)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y : View} {i j : Nat}

def args (x : View) : Args :=
  ⟨x.regs[7].setWidth 32,x.regs[6].setWidth 32,x.regs[2].setWidth 32⟩

def addRef (m : Ram) (i : Nat) := memStore m (inodeAddr i + 32) (inoRefs m i + 1)

def installed (fr : Args) (m : Ram) (i j : Nat) :=
  addRef (initOpenFile fr m (ofileAddr j)) i

theorem init (hj : j < 128) (pc : x.pc = 0x202188) (ptr : x.regs[9] = ofileAddr j) :
    Cert 5 x (fun y => y.pc = 0x2021a3 ∧ y.regs = x.regs ∧
      y.ram = initOpenFile (args x) x.ram (ofileAddr j)) := by
  have ok := area hj
  apply Cert.atPc pc
  slot_step ip202188 with [ptr]
  · simpa using ok.sub 0 4 (by decide)
  slot_step ip20218f with [ptr]
  · exact ok.sub 4 4 (by decide)
  slot_step ip202193 with [ptr]
  · exact ok.sub 8 4 (by decide)
  slot_step ip202197 with [ptr]
  · exact ok.sub 12 4 (by decide)
  slot_step ip20219b with [ptr]
  · exact ok.sub 16 8 (by decide)
  exact .done ⟨rfl,rfl,rfl⟩

theorem fileKind (pc : x.pc = 0x2021a3) (kind : x.regs[1] = 0 ∨ x.regs[1] = 1) :
    Cert 3 x (fun y => y.pc = 0x2021ab ∧ y.regs = Vector.set x.regs 0 x.regs[10] ∧
      y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2021a3 with []
  slot_step ip2021a6 with []
  refine Cert.jcc ip2021a9 0x2021c0 0x2021ab (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  rcases kind with h | h <;> rw [h] <;> rfl

theorem inc (hi : i < 256) (pc : x.pc = 0x2021ab)
    (refAddr : x.regs[8] = inodeAddr i + 32) :
    Cert 3 x (fun y => y.pc = 0x2021c0 ∧ y.regs = Vector.set x.regs 0 x.regs[10] ∧
      y.ram = addRef x.ram i) := by
  apply Cert.atPc pc
  slot_step ip2021ab with [incMem32X,refAddr]
  · exact (FsRecovery.Inode.inode hi).sub 32 4 (by decide)
  slot_step ip2021ae with []
  slot_step ip2021b1 with []
  exact .done ⟨rfl,rfl,rfl⟩

theorem install (hi : i < 256) (kind : x.regs[1] = 0 ∨ x.regs[1] = 1)
    (refAddr : x.regs[8] = inodeAddr i + 32) (hit : stop (some j) x) :
    Cert 13 x (fun y => y.pc = 0x2021dc ∧ y.regs = Vector.set x.regs 0 (bump j) ∧
      y.ram = installed (args x) x.ram i j) := by
  obtain ⟨pc,hj,ptr,idx,zero,_⟩ := hit
  refine (init hj pc ptr).bind (m := 8) ?_
  rintro a ⟨ap,ar,am⟩
  refine (fileKind ap (by rw [ar]; exact kind)).bind (m := 5) ?_
  rintro b ⟨bp,br,bm⟩
  refine (inc hi bp (by simp [br,ar,refAddr])).bind (m := 2) ?_
  rintro c ⟨cp,cr,cm⟩
  apply (test (v := 0) cp (by simp [cr,br,ar,zero])).weaken
  rintro d ⟨dp,dr,dm⟩
  refine ⟨dp,?_,?_⟩
  · rw [dr,cr,br,ar]
    simp [idx]
  · rw [dm,cm,bm,am]
    rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
