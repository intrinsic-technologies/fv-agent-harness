import Kernel.Proofs.ProcessSwitchImagePathHandlers
import Kernel.Proofs.ProcessSwitchImagePathOpen
import Kernel.Proofs.ProcessSwitchImageSimple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open ProcessRun (field lm)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.VisitMkdir.Framed (routedFile)
open RunGuardCold.Fresh (FreshKeepCwd finishAt finishAtCwd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

namespace Path

open SlotModel.ChdirReplay in
theorem chdir : Route 16 := by
  intro w e sig b j i n ip l entry call nr lt stop
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (chdirClosedF ent.origin nr cap)
    exact (denied entry call (by omega) plan lt stop).cut
  obtain ⟨_,head⟩ := front entry call (cost := 183)
    fun o => routedFile o nr (by decide) (by decide) Framed.Safe.routeChdir Framed.Safe.tail2084ec
  obtain ⟨u,h,lu,ul,span,atH,hm,k,a,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    beforeStop head (fun s => s) rfl entry.here.covered lt stop
  rw [nr] at hd
  obtain ⟨_,_,plan⟩ := SlotModel.FsRun.Paths.VisitChdir.chdirBodyF entry.src call pre ent hist fresh hd mt
    (allowedEntry entry.src ent fresh hd mt cap) rd kc hm
  have cov := (span.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨t,c,ut,tl,path,atC,out,nb,_⟩ :=
    beforeStop plan (fun s => .row s) atH cov ul stop
  rcases out with en | en
  · have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt en
    exact nonblocking entry call rp nb (span.trans path) (by omega) tl stop
  have rp := finishAtCwd entry.src call pre ent hist rd kp dk fresh hd mt en
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.VisitChdir.answerLeafFCwd call.env entry.here entry.src chk
    call rp (cost := 1) (by omega) nb
  obtain ⟨m,d,lo,upper,tail,_,pick,res,fr,_⟩ :=
    beforeStop ans (fun s => .answer s) atC (path.traced atH cov).1 tl stop
  exact ⟨m,d,_,by omega,upper,pick.ready (by decide) res,(span.trans path).trans tail,
    FreshKeepCwd.fx fr,fun _ ne => FreshKeepCwd.held fr ne⟩

theorem getcwd : Route 17 := by
  intro w e sig b j i n ip l entry call nr lt stop
  obtain ⟨_,head⟩ := front entry call (cost := 185)
    (fun o => SlotModel.VisitGetcwd.Framed.routedGetcwd o nr)
  obtain ⟨u,h,lu,ul,span,atH,hm,k,a,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    beforeStop head (fun s => s) rfl entry.here.covered lt stop
  rw [nr] at hd
  obtain ⟨_,plan⟩ := SlotModel.VisitGetcwd.bodyFilter entry.src call pre ent hist rd kc kp hm
    fresh hd mt
  have cov := (span.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨t,c,ut,tl,path,_,⟨en,value⟩,_⟩ :=
    beforeStop plan (fun s => .getcwd s) atH cov ul stop
  have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt en
  exact nonblocking entry call rp value.nonblocking (span.trans path) (by omega) tl stop

theorem route (r : Addr) (ok : r.toNat = 4 ∨ 8 ≤ r.toNat ∧ r.toNat ≤ 17) : Route r := by
  intro w e sig b j i n ip l entry call nr lt stop
  have split : r.toNat = 4 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 ∨ r.toNat = 11 ∨
      r.toNat = 12 ∨ r.toNat = 13 ∨ r.toNat = 14 ∨ r.toNat = 15 ∨ r.toNat = 16 ∨
      r.toNat = 17 := by omega
  rcases split with h | h | h | h | h | h | h | h | h | h | h
  · rw [show r = 4 from BitVec.eq_of_toNat_eq h] at nr
    exact openFile entry call nr lt stop
  · rw [show r = 8 from BitVec.eq_of_toNat_eq h] at nr
    exact stat8 entry call nr lt stop
  · rw [show r = 9 from BitVec.eq_of_toNat_eq h] at nr
    exact stat9 entry call nr lt stop
  · rw [show r = 10 from BitVec.eq_of_toNat_eq h] at nr
    exact chmod entry call nr lt stop
  · rw [show r = 11 from BitVec.eq_of_toNat_eq h] at nr
    exact getdents entry call nr lt stop
  · rw [show r = 12 from BitVec.eq_of_toNat_eq h] at nr
    exact mkdir entry call nr lt stop
  · rw [show r = 13 from BitVec.eq_of_toNat_eq h] at nr
    exact rmdir entry call nr lt stop
  · rw [show r = 14 from BitVec.eq_of_toNat_eq h] at nr
    exact unlink entry call nr lt stop
  · rw [show r = 15 from BitVec.eq_of_toNat_eq h] at nr
    exact renameFile entry call nr lt stop
  · rw [show r = 16 from BitVec.eq_of_toNat_eq h] at nr
    exact chdir entry call nr lt stop
  · rw [show r = 17 from BitVec.eq_of_toNat_eq h] at nr
    exact getcwd entry call nr lt stop

end Path

theorem pathImages : PathImages := by
  intro w e sig b j i n ip l v entry call nr ne lt _ user _
  have stop : Path.Stop w e sig b i l := fun step =>
    absurd ((step.priv entry.here.boot.1).symm.trans user) (by decide)
  obtain ⟨t,c,r,lo,hi,ready,path,fx,held⟩ :=
    Path.route (regRax (traceWith e sig b j).cpu) nr entry call rfl lt stop
  exact ImageCut.ofAnswer lo hi ready ((held v ne).mono fun _ hp => hp.held)
    (Path.reads entry path ne (held v ne)) ne (fx v)

end Kernel.Proofs.Direct.ProcessSwitch
