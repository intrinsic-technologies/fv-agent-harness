import Kernel.Proofs.FamilyPathsRemoveModeSites
import Kernel.Proofs.FamilyPathsRemoveTarget
import Kernel.Proofs.WordCompareOpenMode

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat}

def Kind.offsetReg : Kind → Fin 32
  | .rmdir => ⟨1,by decide⟩
  | .unlink => ⟨2,by decide⟩

def Kind.wrong (q : Kind) (m : Ram) (j : Nat) : Bool :=
  let dir := (0xf000 &&& inoMode m j) == 0x4000
  match q with
  | .rmdir => !dir
  | .unlink => dir

def Kind.typeError : Kind → Addr
  | .rmdir => 0xffffffffffffffec
  | .unlink => 0xffffffffffffffeb

structure Selected (q : Kind) (i : Fin 16) (rs : Regs) (m : Ram) (j : Nat) (x : View) : Prop
    extends Base i rs m x where
  index : x.regs[q.index] = (BitVec.ofNat 32 j).setWidth 64
  offset : x.regs[q.offsetReg] = BitVec.ofNat 64 (8296*j)

theorem Base.classify (h : Base i rs m x) (pc : x.pc = q.pc 79) (hi : j < 256)
    (idx : x.regs[q.index] = (BitVec.ofNat 32 j).setWidth 64) :
    PhysicalJournal.Cert 6 x (fun y =>
      y.pc = (if q.wrong m j then q.pc 47 else q.pc 112) ∧
      y.regs[0] = q.typeError ∧ Selected q i rs m j y) := by
  apply AvoidCert.atPc pc
  cases q
  case' rmdir =>
    change x.regs[7] = _ at idx
    have readIdx (r : Regs) : r[Kind.rmdir.index] = r[7] := rfl
    have readOff (r : Regs) : r[Kind.rmdir.offsetReg] = r[1] := rfl
    jstep (markOther _ _ ip20480f rfl unchanged rfl) with [idx,Open.Mode.scale hi]
    jstep (markOther _ _ ip204816 rfl unchanged rfl) with []
    jstep (markOther _ _ ip20481b rfl unchanged rfl) with
      [Direct.EntryRestore.Nic.Wait.mask,Open.Mode.modeEa,Direct.UserMap.and_value,h.ram]
    · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
    jstep (markOther _ _ ip204821 rfl unchanged rfl) with []
    jstep (markOther _ _ ip204828 rfl unchanged rfl) with [Direct.PrepMap.cmpImm32]
    refine AvoidCert.jcc (markOther _ _ ip20482e rfl unchanged rfl) 0x2047ef 0x204830
      (by decide +kernel) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,?_,⟨?_,?_,?_,?_,rfl⟩,?_,?_⟩
    · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
      rfl
  case' unlink =>
    change x.regs[1] = _ at idx
    have readIdx (r : Regs) : r[Kind.unlink.index] = r[1] := rfl
    have readOff (r : Regs) : r[Kind.unlink.offsetReg] = r[2] := rfl
    jstep (markOther _ _ ip2049af rfl unchanged rfl) with [idx,Open.Mode.scale hi]
    jstep (markOther _ _ ip2049b6 rfl unchanged rfl) with []
    jstep (markOther _ _ ip2049bb rfl unchanged rfl) with
      [Direct.EntryRestore.Nic.Wait.mask,Open.Mode.modeEa,Direct.UserMap.and_value,h.ram]
    · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
    jstep (markOther _ _ ip2049c1 rfl unchanged rfl) with []
    jstep (markOther _ _ ip2049c8 rfl unchanged rfl) with [Direct.PrepMap.cmpImm32]
    refine AvoidCert.jcc (markOther _ _ ip2049ce rfl unchanged rfl) 0x20498f 0x2049d0
      (by decide +kernel) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,?_,⟨?_,?_,?_,?_,rfl⟩,?_,?_⟩
    · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je]
      rfl
  all_goals simp [Kind.typeError,readIdx,readOff,h.sp,h.bp,h.bx,h.stride,idx]

theorem Resolved.classify (h : Resolved q i rs m x) (ok : x.regs[0] = 0)
    (present : inoWord x.ram ≠ 0xffffffff) :
    let j := (inoWord x.ram).toNat
    j < 256 ∧ PhysicalJournal.Cert (6+6) x (fun y =>
      y.pc = (if q.wrong x.ram j then q.pc 47 else q.pc 112) ∧
      y.regs[0] = q.typeError ∧ Selected q i rs x.ram j y) := by
  have hi := (h.success ok).ino.resolve_right present
  refine ⟨hi,(h.target ok).bind (m := 6) ?_⟩
  rintro y ⟨pc,idx,base⟩
  exact base.classify (pc.trans (ite_eq_right present)) hi (by simpa using idx)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
