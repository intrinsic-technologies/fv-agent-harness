import Kernel.Proofs.ProcessFilesOpenEffectGeneration
import Kernel.Proofs.ProcessFilesOpenEffectDomain
import Kernel.Proofs.ProcessFilesOpenEffectOrigin
import Kernel.Proofs.ProcessFilesDomainInsert

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths (nextInode)
open SlotModel.FsRun.SysOpen.Effect (Creation)
open SlotModel.SysSeek (ReadByte)
open ProcessView.Files (Inode generation nameAt parent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {v : Inode} {i : Nat} {p : Fin 16} {x : PlatformState} {z y u : View}

theorem Header.symm (h : Header m n i) : Header n m i :=
  fun off bits ok => (h off bits ok).symm

theorem Header.old (h : Header m n v.val) (live : generation n v ≠ 0) : OldLink m n v := by
  have id : generation m v = generation n v := by rw [generation_read,generation_read,h.id]
  exact ⟨fun eq => live (id.symm.trans eq),h.linkEq,h.parentEq,fun _ => ⟨h.name,h.symm.name⟩⟩

theorem existingDomain (dom : Domain m) (rest : Rest m n i) (head : Header m n i)
    (next : nextInode n ≠ 0) : Domain n := by
  have header (j : Nat) (hj : j < 256) : Header m n j := by
    by_cases eq : i = j
    · exact eq ▸ head
    exact .ofFields (rest j hj eq)
  have root : inoParent m 0 = inoParent n 0 := header 0 (by decide) 24 32 (by decide)
  exact dom.transport (root.symm.trans dom.links.root) next
    fun a _ live _ => (header a.val a.isLt).old live

theorem rootKept (dom : Domain m) (pos : 1 ≤ i) (other : Rest m n i) :
    inoParent n 0 = 0 := by
  have same : inoParent m 0 = inoParent n 0 := other 0 (by decide) (by omega) 24 32 (by decide)
  exact same.symm.trans dom.links.root

theorem creationDomain (dom : Domain x.cpu.external) (src : Origin x p z y)
    (lookup : DomainLookup x p z) (ok : z.regs[0] = 0)
    (dir : (memLoad z.ram 0x123fee0 32).toNat < 256)
    (miss : memLoad y.ram 0x123fee4 32 = 0xffffffff)
    (made : Creation p i y u) (init : Allocated p z y u ⟨i,made.bound⟩)
    (rest : Rest u.ram n i) (head : Header u.ram n i) (next : nextInode n ≠ 0) :
    Domain n := by
  obtain ⟨name,bytes,absent⟩ := lookup.missing ok (src.ino.trans miss)
  let child : Inode := ⟨i,made.bound⟩
  have other := src.before.rest.trans (init.other.trans rest)
  have link : inoNlink u.ram i = inoNlink n i := head 28 32 (by decide)
  have label : nameAt n child name := Header.name (u := child) head (init.name bytes)
  have parentField : inoParent u.ram i = inoParent n i := head 24 32 (by decide)
  have up : parent n child = (memLoad z.ram 0x123fee0 32).toNat := by
    have par := (init.parent ⟨_,dir⟩ rfl).1
    change inoParent u.ram i = BitVec.ofNat 32 (memLoad z.ram 0x123fee0 32).toNat at par
    rw [parent_read]
    change (inoParent n i).toNat = _
    rw [← parentField,par,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine dom.insert (p := child) (rootKept dom made.positive other) next
    (link.symm.trans init.link) label (by rw [up]; exact absent) ?_
  intro a ne _ live _
  exact OldLink.ofFields (other a.val a.isLt (fun eq => ne (Fin.ext eq.symm))) live

theorem domainRead (dom : Domain m) (fr : Frame ReadByte m n) : Domain n :=
  dom.frame (fr.mono fun _ hp => .inl (.inl hp))

end Kernel.Proofs.Direct.ProcessFiles.OpenResult

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRun.Paths (nextInode)
open OpenResult
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable [Kernel.Proofs.NetworkConfig]

theorem openDomain : AtResult Domain AtDomainReturn := by
  intro w e sig b j p n ip t c _ _ stop dom
  obtain ⟨_,_,_,_,arr,_,z,v,res,lookup,ret,vm⟩ := stop
  have start := arr.records.trans (resolveReads res)
  have last : Frame ReadByte v.ram c.cpu.external := vm.mem.mono fun _ hp => hp.input
  rcases ret with early | ⟨y,u,i,d,hs,acc,hi,cause,out⟩
  · exact domainRead dom (start.trans ((early.ram.mono fun _ hp => readScratch hp).trans last))
  have src := origin arr dom.next res hs acc
  cases out with
  | full _ old ex =>
    obtain ⟨a,af,back⟩ := ex
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · rw [back.ram] at last
      have fr := fullReads hi af
      rw [present.tail.ram] at fr
      exact domainRead dom (start.trans ((splitReads hs).trans (fr.trans last)))
    rw [made.tail.created] at old
    exact absurd old (by decide)
  | ok _ success =>
    obtain ⟨rest,head,_⟩ := OpenResult.installed hi success vm
    have next := successCounter hi success vm
    rcases cause with ⟨_,present⟩ | ⟨miss,made⟩
    · rw [present.tail.ram] at rest head next
      exact existingDomain dom (src.before.rest.trans rest)
        ((Header.ofFields (src.before i hi)).trans head) (by rw [next]; exact src.next)
    exact creationDomain dom src lookup hs.ok (res.success hs.ok).1 miss made (allocated hs made)
      rest head (by rw [next]; exact createdCounter made)
  | undo _ created failed =>
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · exact (created (by rw [present.tail.created]; decide)).elim
    have init := allocated hs made
    have other := src.before.rest.trans (init.other.trans (released hi failed vm).1)
    have next : nextInode c.cpu.external ≠ 0 := by
      rw [failedCounter hi failed vm]
      exact createdCounter made
    refine dom.transport (rootKept dom made.positive other) next ?_
    intro a _ live link
    refine OldLink.ofFields ?_ live
    apply other a.val a.isLt
    intro eq
    change i = a.val at eq
    have busy := live
    rw [generation_read,← eq] at busy
    have gone := (rollbackLive hi failed vm busy).2
    rw [eq] at gone
    exact link (UInt32.toBitVec_inj.mp ((nlink_read c.cpu.external a).trans gone))

end Kernel.Proofs.Direct.ProcessFiles.Regular
