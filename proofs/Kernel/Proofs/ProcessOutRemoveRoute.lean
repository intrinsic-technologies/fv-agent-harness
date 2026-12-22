import Kernel.Proofs.ProcessOutRemoveJournal
import Kernel.Proofs.FamilyPathsRemoveHandlerFilter
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.PutJournal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open NetRun.DenialVisit (Widen)
set_option autoImplicit false

def withTable (P : Addr → Prop) (p : Addr) : Prop :=
  Widen P p ∨ Window 0x222ae0 0x206800 p

end Kernel.Proofs.Direct.ProcessOutside.PutJournal

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.OutRemoveRead [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen =>
    Kernel.Proofs.Direct.ProcessOutside.PutJournal.withTable,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert =>
    Kernel.Proofs.Direct.ProcessOutside.PutJournal.Cert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above =>
    Kernel.Proofs.Direct.ProcessOutside.PutJournal.above
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.enter
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Resolved.classify
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Base.noEntry
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.guardName
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.permission
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.empty
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Exit.success
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.locate
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.Located.refs
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.Located.beginScan
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.read
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.mask
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.advance

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoParent)
open Kernel.Proofs.Direct.ProcessOutside
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
  renaming status → statusRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Exit
  renaming restore → restoreRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Resolved
  renaming target → targetRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Base
  renaming noEntry → noEntryRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Resolved
  renaming classify → classifyRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
  renaming guardName → guardRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected
  renaming permission → permissionRead
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {w : InitialWorld}

theorem Resolved.routeOutside (h : Resolved q i rs m x) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) (kept : Frame (Window 0x62a9c0 22) m x.ram) :
    (∃ cost, PutJournal.Cert cost x (PathResultF rs m)) ∨
    (∃ cost j, 4 ≤ j ∧ j < 256 ∧ 3 ≤ (inoParent x.ram j).toNat ∧
      PutJournal.Cert cost x (fun y =>
      y.pc = q.edit ∧ Selected q i rs x.ram j y)) := by
  have saved : PathEffectF m x.ram := ⟨h.effect,kept⟩
  by_cases ok : x.regs[0] = 0
  case neg =>
    refine .inl ⟨2+4,AvoidCert.bind (statusRead h.pc) (k := 4) ?_⟩
    rintro y ⟨pc,regs,ram⟩
    refine (restoreRead h.exit (pc.trans (ite_eq_right ok)) (by rw [regs,h.sp])
      (by rw [regs,h.stride]) (r := x.regs[0]) (by rw [regs]) ram).weaken ?_
    exact fun _ ret => ret.resultF h.nonblocking saved
  by_cases absent : inoWord x.ram = 0xffffffff
  · refine .inl ⟨6+6,AvoidCert.bind (targetRead h ok) (k := 6) ?_⟩
    rintro y ⟨pc,_,base⟩
    refine (noEntryRead base (pc.trans (ite_eq_left absent)) h.exit).weaken ?_
    exact fun _ ret => ret.resultF (by decide) saved
  let j := (inoWord x.ram).toNat
  obtain ⟨hi,selected⟩ := classifyRead h ok absent
  by_cases bad : q.wrong x.ram j = true
  · refine .inl ⟨12+4,AvoidCert.bind selected (k := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (restoreRead h.exit (q := q) (pc.trans (ite_eq_left bad)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ret.resultF (by cases q <;> decide) saved
  rcases guardRead q i hi h.exit with ⟨cost,fail⟩ | ⟨root,cost,guard⟩
  · refine .inl ⟨12+cost,AvoidCert.bind selected (k := cost) ?_⟩
    rintro y ⟨pc,_,s⟩
    refine (fail y s (pc.trans (ite_eq_right bad))).weaken ?_
    exact fun _ ret => ret.resultF (by decide) saved
  let d := (dirWord x.ram).toNat
  have access : PutJournal.Cert (12+cost+12) x (fun y =>
      y.pc = (if deniedMask i x.ram d &&& 3 = 0 then q.edit else q.pc 47) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ Selected q i rs x.ram j y) := by
    have first : PutJournal.Cert (12+cost) x (fun y =>
        y.pc = q.perm ∧ Selected q i rs x.ram j y) := by
      refine AvoidCert.bind selected (k := cost) ?_
      rintro y ⟨pc,_,s⟩
      exact guard y s (pc.trans (ite_eq_right bad))
    refine AvoidCert.bind first (k := 12) ?_
    rintro y ⟨pc,s⟩
    exact permissionRead s pc (h.success ok).dir (by simp only [d,BitVec.ofNat_toNat,BitVec.setWidth_eq])
  by_cases pass : deniedMask i x.ram d &&& 3 = 0
  · have lo : 4 ≤ j := by
      apply ordinary (h.effect.tables rt) (h.uid uid) bad (fun r => (root r).1)
      unfold j
      rw [(h.success ok).parent absent]
      exact pass
    have parent : 3 ≤ (inoParent x.ram j).toNat := by
      apply Direct.ProcessFiles.moveBound (h.effect.tables rt).boot.key (h.uid uid)
      unfold j
      rw [(h.success ok).parent absent]
      exact pass
    refine .inr ⟨_,j,lo,hi,parent,access.weaken ?_⟩
    rintro y ⟨pc,_,s⟩
    exact ⟨pc.trans (ite_eq_left pass),s⟩
  · refine .inl ⟨12+cost+12+4,AvoidCert.bind access (k := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (restoreRead h.exit (q := q) (pc.trans (ite_eq_right pass)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ret.resultF (by decide) saved

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
