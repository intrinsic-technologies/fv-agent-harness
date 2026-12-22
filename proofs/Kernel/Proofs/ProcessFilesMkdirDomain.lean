import Kernel.Proofs.ProcessFilesMkdirLabel
import Kernel.Proofs.ProcessFilesMkdirTables
import Kernel.Proofs.ProcessFilesDomainInsert
import Kernel.Proofs.ProcessFilesMkdirVacant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open SlotModel.FsRun.Paths
open SlotModel.FsRun.SysOpen.Effect (CopySemantics)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem mkdirDomain (copy : CopySemantics) : AtResult Domain MkdirAtVacant := by
  intro w e sig b j i n ip t c _ _ stop old
  obtain ⟨_,_,_,_,h,arr,_,_,_,z,_,_,_,vacant,res,v,rel,ret⟩ := stop
  have entry := old.frame (arr.scalar.tables.mono fun _ hp => .inl hp)
  have carry {m r : Ram} (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m r)
      (d : Domain m) : Domain r :=
    d.frame ((mkdirScratch fr).mono fun _ hp => .inl (.inl hp))
  refine Domain.frame (m := v.ram) ?_ (rel.mem.mono fun _ hp =>
    FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))
  rcases ret with ⟨_,_,back⟩ | ⟨missing,failed | ready⟩
  · rw [back.ram]
    exact carry res.frame entry
  · obtain ⟨_,_,prep,back,_⟩ := failed
    rw [back.ram]
    exact carry prep.scratch entry
  obtain ⟨m,p,x,q,prep,_,pos,hi,free,source,clear,names,back⟩ := ready
  rw [back.ram]
  have prev := carry prep.scratch entry
  have fr := names.frame hi
  have made := directoryMade pos hi free source clear fr
  have root : inoParent m 0 = inoParent q 0 :=
    made.keep (j := 0) (by decide) (Nat.ne_of_lt pos) 24 32 (by decide)
  obtain ⟨label,src,excluded⟩ := vacant missing
  have absent := excluded ((mkdirScratch prep.scratch).mono fun _ hp => .inl hp)
  have up := mkdirUp hi source clear fr
  rw [← up] at absent
  refine prev.insert (p := ⟨p,hi⟩) (root.symm.trans prev.links.root)
    (mkdirNext hi source clear fr) (clear.fields hi fr).2.2.2
    (mkdirLabel copy hi source clear names src) absent ?_
  intro u ne _ live _
  exact OldLink.ofFields (made.keep u.isLt (fun eq => ne (Fin.ext eq))) live

theorem mkdirDomainRow (plan : ProcessPath.DomainPlan) (copy : CopySemantics)
    (denied : DenialRow Domain) (scalar : ScalarRow Domain) :
    CallRow Domain (fun nr => nr = 12) :=
  mkdirRowVacant plan denied scalar (mkdirDomain copy)

end Kernel.Proofs.Direct.ProcessFiles.Regular
