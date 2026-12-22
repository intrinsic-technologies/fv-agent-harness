import Kernel.Proofs.ProcessFilesDomainChdirBody
import Kernel.Proofs.ProcessFilesDomainChdirAnswer
import Kernel.Proofs.ProcessFilesDomainChdirState
import Kernel.Proofs.ProcessFilesDomainRmdir

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRun.Paths.VisitChdir (chdirBodyIndex)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.ProcessRun (chdirStoreRam chdirClearRam)
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv inodeAddr inoRefs inoNlink inoId)
open Direct.ProcessRun (fieldAddr)
open RunGuardCold.Fresh (finishAt finishAtCwd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem chdirAccount {P : Ram → Prop} (read : Framed P) (reply : ReplyFrame P)
    (swap : ∀ {m} (slot : Fin 16) {n o}, n < 256 → o < 256 →
      memLoad m (fieldAddr slot 688) 32 = 1 →
      memLoad m (fieldAddr slot 724) 32 = BitVec.ofNat 32 o →
      (0xf000 : BitVec 32) &&& memLoad m (inodeAddr n + 16) 32 = 0x4000 →
      P m → P (chdirStoreRam m slot n o))
    (drop : ∀ {m o}, 4 ≤ o → o < 256 → RamfsInv FsRun.poolWords m →
      inoId m o ≠ 0 → inoRefs m o ||| inoNlink m o = 0 → P m →
      P (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o))
    (schedule : AfterAnswer P) : CallRow P (fun nr => nr = 16) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact readReply reply schedule ent call cov next old
      (m := 201) (r := 0xfffffffffffffff3) (by decide) fun src =>
        SlotModel.ChdirReplay.chdirClosedF src.origin (BitVec.eq_of_toNat_eq nr) cap
  obtain ⟨u,h,front,le,arr⟩ := KeyHandoff.before_user (arrival ent call nr (by decide))
    rfl call.covered (fun tick => tick.2.1) next.order next.user
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  have held := reply before old
  obtain ⟨cost,pos,plan⟩ := chdirBodyIndex read swap drop held ent.src call pre src hist fresh hd mt
    (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  obtain ⟨cover,actual,_⟩ := front.traced rfl call.covered
  obtain ⟨t,c,bound,hi,_,atT,done,nb,kept⟩ :=
    ProcessSwitch.byUser plan (fun tick => tick.check.1.1.1.1.kernel) actual cover le next.user
  have start := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  subst c
  rcases done with no | yes
  · exact scalar reply schedule ent call cov next hi
      (finishAt ent.src call pre src hist rd kp dk fresh hd mt no) nb (by omega) kept
  have checked := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have ret := RunGuardCold.Fresh.VisitChdir.answerCwdRecords (cost := 1)
    call.env ent.here ent.src checked call
    (finishAtCwd ent.src call pre src hist rd kp dk fresh hd mt yes) (by omega) nb
  obtain ⟨m,d,elapsed,before,_,_,pick,res,fr⟩ :=
    ProcessSwitch.byUser ret (fun hit => hit.1.1.kernel.priv.1) rfl (cov.mono hi) hi next.user
  exact schedule ent (pick.ready (by decide) res) cov next (by omega) before (reply fr kept)

theorem chdirRow {P : Ram → Prop} (read : ∀ {r t}, Frame ReadByte r t → P r → P t)
    (swap : ∀ {m} (slot : Fin 16) {n o}, n < 256 → o < 256 → P m → P (chdirStoreRam m slot n o))
    (drop : ∀ {m o}, 4 ≤ o → o < 256 → RamfsInv FsRun.poolWords m → P m →
      P (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o))
    (schedule : AfterAnswer P) : CallRow P (fun nr => nr = 16) :=
  chdirAccount (P := P) (readRecords read) (readSaved read)
    (by
      intro m i n o hi ho _ _ _ prior
      exact swap i hi ho prior)
    (fun lo hi fs _ _ prior => drop lo hi fs prior) schedule

theorem chdirDomain (answer : AfterAnswer Domain) : CallRow Domain (fun nr => nr = 16) :=
  chdirRow (P := Domain) (fun fr old => old.read fr) Domain.chdirStore Domain.chdirFree answer

end Kernel.Proofs.Direct.ProcessFiles.Regular
