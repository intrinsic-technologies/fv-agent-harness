import Kernel.Proofs.ProcessFilesOpenEffectOrigin
import Kernel.Proofs.ProcessFilesOpenEffectAllocation
import Kernel.Proofs.ProcessFilesOpenEffectTail
import Kernel.Proofs.ProcessFilesOpenEffectDelta

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen.Effect (Existing Creation request)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {x c : PlatformState} {p : Fin 16} {d : Fin 32} {rs : Direct.ProcessRun.Regs}
  {z y u t : View} {v : Inode} {count k : Nat}

def Done (x c : PlatformState) (p : Fin 16) : Prop :=
  Changes x c p ∧ (c.cpu.GPR[0].toInt < 0 ∨
    Open x c p (user x p) x.cpu.GPR[7].toNat x.cpu.GPR[6].toNat c.cpu.GPR[0].toNat)

def Found (x : PlatformState) (p : Fin 16) (z : View) : Prop :=
  ∀ {path}, PathAt x p x.cpu.GPR[7].toNat path →
    ProcessPath.Lookup x.cpu.external path z 0x123fee0 0x123fee4 0x629400

private theorem descriptor (src : Origin x p z y) (fl : u.regs[3] = y.regs[3])
    (post : Mode.Success rs u count v.val p d k t) (vm : Matches t (view c)) :
    c.cpu.GPR[0].toInt ≥ 0 ∧ ∃ o, File c p c.cpu.GPR[0].toNat o v ∧
      offset c.cpu.external o = 0 ∧ flags c.cpu.external o = x.cpu.GPR[6].toNat &&& 0x403 := by
  obtain ⟨ax,o,_,file,pos,mask⟩ := published v.isLt post vm
  rw [fl,src.flags] at mask
  have fd : (BitVec.ofNat 64 d.val).toNat = d.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have index : c.cpu.GPR[0].toNat = d.val := (congrArg BitVec.toNat ax).trans fd
  refine ⟨?_,o,by rw [index]; exact file,pos,mask⟩
  rw [ax]
  change (BitVec.ofNat 64 d.val).toInt ≥ 0
  rw [BitVec.toInt_eq_toNat_cond,fd]
  split <;> omega

theorem present (src : Origin x p z y) (lookup : Found x p z)
    (idx : memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 v.val)
    (old : Existing p v.val y u) (post : Mode.Success rs u count v.val p d k t)
    (vm : Matches t (view c)) : Done x c p := by
  obtain ⟨ok,o,file,pos,mask⟩ := descriptor (v := v) src old.flags post vm
  obtain ⟨rest,head,route⟩ := installed v.isLt post vm
  have start : Kept x.cpu.external u.ram := by rw [old.tail.ram]; exact src.before
  have all := start.rest.trans rest
  have same := (Header.ofFields (start v.val v.isLt)).trans head
  have needed : Route.Need u.ram v.val u.regs[3] u.regs[13] ↔
      x.cpu.GPR[6].toNat &&& 0x200 ≠ 0 := by
    rw [old.tail.ram,old.flags,old.tail.created,← src.flags,← truncFlag]
    exact ⟨fun h => h.1,fun h => ⟨h,by decide,old.auth.trunc h⟩⟩
  refine ⟨Changes.atSlot (v := v) all ?_,.inr ⟨o,v,file,pos,mask,src.valid,?_,?_⟩⟩
  · split at route
    · rename_i cut
      exact .inr (.inr ⟨same.id,ok,⟨o,file⟩,needed.mp cut,route⟩)
    exact .inl (join (start v.val v.isLt) route)
  · intro trunc
    rw [ite_eq_left (needed.mpr trunc)] at route
    rw [size_read,route] <;> rfl
  · intro path given
    have found := (lookup given).present v (by
      rw [src.ino,idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
    refine ⟨all.existing same found,.inr ⟨found,?_,?_⟩⟩
    · rw [generation_read,generation_read,same.id]
    · have can := (permission y.ram v _ _).mp old.auth.allowed
      rw [src.flags,src.access,requested] at can
      exact src.can can

theorem created (src : Origin x p z y) (lookup : Found x p z)
    (missing : memLoad y.ram 0x123fee4 32 = 0xffffffff)
    (made : Creation p v.val y u) (init : Allocated p z y u v)
    (post : Mode.Success rs u count v.val p d k t) (vm : Matches t (view c)) :
    Done x c p := by
  obtain ⟨_,o,file,pos,mask⟩ := descriptor (v := v) src made.flags post vm
  obtain ⟨rest,head,route⟩ := installed v.isLt post vm
  have skip : ¬ Route.Need u.ram v.val u.regs[3] u.regs[13] := by
    intro need
    have h := need.2.1
    rw [made.tail.created] at h
    exact absurd h (by decide)
  rw [ite_eq_right skip] at route
  have amount : inoSize u.ram v.val = inoSize c.cpu.external v.val := route 8 64 (by decide)
  have zero := amount.symm.trans init.size
  have len : size c.cpu.external v = 0 := by rw [size_read,zero] <;> rfl
  have free := (src.before v.val v.isLt).id.trans init.free
  have other := src.before.rest.trans (init.other.trans rest)
  refine ⟨Changes.atSlot (v := v) other (.inr (.inl ⟨free,fun _ => zero⟩)),
    .inr ⟨o,v,file,pos,mask,src.valid,fun _ => len,?_⟩⟩
  intro path given
  obtain ⟨parentSlot,name,base,eq,found,dir,num,bytes⟩ :=
    (lookup given).missing (src.ino.trans missing)
  obtain ⟨par,can⟩ := init.parent parentSlot num
  have positive : v.val ≠ 0 := Nat.ne_of_gt made.positive
  have nz : v ≠ 0 := fun he => positive (congrArg Fin.val he)
  have parentNe : v.val ≠ parentSlot.val := by
    intro same
    cases found with
    | root => exact positive same
    | child _ _ _ live _ _ _ =>
      rw [same] at free
      exact live ((generation_read _ _).trans free)
  have above := Header.ofFields (other _ parentSlot.isLt parentNe)
  have parentEq : parent c.cpu.external v = parentSlot.val := by
    rw [← head.parentEq,parent_read,par,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have live : generation c.cpu.external v ≠ 0 := by
    rw [generation_read,← head.id,init.id]
    exact src.next
  have link : ramReadU32 c.cpu.external (inode v + 28) = 1 :=
    UInt32.toBitVec_inj.mp ((nlink_read _ _).trans (route.links.symm.trans init.link))
  have flag := made.create
  rw [src.flags] at flag
  refine ⟨?_,.inl ⟨by rw [generation_read,free],createFlag flag,?_,len,?_,
    parentSlot,parentEq,src.can can⟩⟩
  · rw [eq]
    exact .child (other.creation positive free found) (above.modeEq ▸ dir) nz live link parentEq
      (head.name (init.name bytes))
  · rw [← head.ownerEq,owner_read,init.owner,src.uid]
  · rw [← head.modeEq,mode_read,init.mode,src.mode,createdMode]

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
