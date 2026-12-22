import Kernel.Proofs.ProcessFilesOpenSplit
import Kernel.Proofs.ProcessFilesTail
import Kernel.Proofs.ProcessFilesPublished

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Signed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {x y y0 z u v : View} {i d : Nat} {p : Fin 16} {m : Ram} {rs : Direct.ProcessRun.Regs}

open Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec.Guarantees.ProcessView.Files (File Description offset flags)

def Returned (rs : Direct.ProcessRun.Regs) (p : Fin 16) (z v : View) : Prop :=
  HeadExit rs z v ∨
    ∃ y u i, ∃ d : Fin 32, AtSplit rs p z y ∧ (rs[2].setWidth 32 &&& 3#32) ≠ 3#32 ∧
      i < 256 ∧ y.regs[2] = BitVec.ofNat 64 d.val ∧
      ((memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨ MadeTail y u) ∧
      Open.Mode.Outcome rs u poolWords i p d v

theorem Returned.success {c : PlatformState} (h : Returned rs p z v)
    (mt : Matches v (view c)) (ok : c.cpu.GPR[0].toInt ≥ 0) :
    ∃ y u i, ∃ d : Fin 32, ∃ k, AtSplit rs p z y ∧ (rs[2].setWidth 32 &&& 3#32) ≠ 3#32 ∧
      i < 256 ∧ y.regs[2] = BitVec.ofNat 64 d.val ∧
      ((memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨ MadeTail y u) ∧
      Open.Mode.Success rs u poolWords i p d k v := by
  change (view c).regs[0].toInt ≥ 0 at ok
  rw [mt.regs] at ok
  rcases h with err | ⟨y,u,i,d,hs,acc,hi,fd,cause,out⟩
  · have neg := err.value
    rw [BitVec.msb_eq_toInt] at neg
    simp only [decide_eq_true_eq] at neg
    omega
  have noFull : Open.Mode.choice u ≠ none := by
    intro eq
    rw [out.result.ax,Open.Mode.value,eq] at ok
    change (-24 : Addr).toInt ≥ 0 at ok
    exact absurd ok (by decide)
  cases out with
  | ok selected body => exact ⟨y,u,i,d,_,hs,acc,hi,fd,cause,body⟩
  | full no _ _ | undo no _ _ => exact (noFull no).elim

theorem Returned.fdTwo {c : PlatformState} (h : Returned rs p z v)
    (mt : Matches v (view c)) (ok : c.cpu.GPR[0].toInt ≥ 0)
    (free : FreeTwo m p) (res : OpenResolved rs m z) :
    c.cpu.GPR[0] = 2 ∧ ∃ o u, File c p 2 o u ∧ offset c.cpu.external o = 0 := by
  obtain ⟨y,u,i,d,k,hs,_,hi,fd,_,post⟩ := h.success mt ok
  obtain ⟨ax,o,_,held,pos,_⟩ := published hi post mt
  have two := fd.symm.trans (selectedTwo free res hs)
  have nat := congrArg BitVec.toNat two
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at nat
  change d.val = 2 at nat
  rw [nat] at held
  exact ⟨ax.trans two,o,_,held,pos⟩

variable [Kernel.Proofs.NetworkConfig]

theorem bodyPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches z (view a))
    (res : OpenResolved rs m z) (proc : rs[7] = Direct.ProcessRun.entryAddr p)
    (bad : z.regs[0] ≠ 0 → z.regs[0].msb = true) (rt : RuntimeTables w z.ram)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ v, (Returned rs p z v ∧ OpenDone w rs p z v ∧ Frame (AwayKeep p) z.ram v.ram) ∧
        Matches v (view c)) := by
  obtain ⟨n0,cert⟩ := headA res bad proc
  refine relStepRP (b := b) handler hrd.toReady kc hm mt cert ?_
  rintro l c y seg hc out rel
  rcases out with hx | ⟨hs,acc⟩
  · exact ⟨0,.here ⟨seg,y,⟨.inl hx,doneHead hx.basic rt,hx.ram.mono fun _ hq => (awayScratch hq).2⟩,rel⟩⟩
  apply extendP seg
  obtain ⟨c1,pl⟩ := splitPlanP (b := b) (k := l) handler (Paths.pathHighReady hrd seg) seg.kernel hc
    rel res hs proc
  obtain ⟨c2,total⟩ := RunGuardCold.Cost.bindVariable pl
    (S := fun l' c' => SegEnd w e sig b l c l' c' ∧ ∃ v, (Returned rs p z v ∧ OpenDone w rs p z v ∧
      Frame (AwayKeep p) z.ram v.ram) ∧ Matches v (view c'))
    (by
    rintro l2 c2 ⟨s2,u,out,um⟩
    rcases out with hx | ⟨i,hi,ino,tl⟩ | made
    · exact ⟨0,.here ⟨s2,u,⟨.inl hx,doneHead hx.basic rt,hx.ram.mono fun _ hq => (awayScratch hq).2⟩,um⟩⟩
    · apply extendP s2
      obtain ⟨d,fd,cert⟩ := existingSelected rt res hs proc tl hi ino uid
      have fk : Frame (OpenKeep p) z.ram u.ram := by rw [tl.ram]; exact splitKeep hs
      have fa : Frame (AwayKeep p) z.ram u.ram := by rw [tl.ram]; exact splitAway hs
      have fc : Frame ChanKeep z.ram u.ram := by rw [tl.ram]; exact (splitFrame hs).mono chanTail
      refine relStepP (b := b) handler s2.ready s2.kernel um cert ?_
      rintro l3 c3 v s3 ⟨out,rtv,fresh⟩ vm
      exact ⟨0,.here ⟨s3,v,⟨.inr ⟨y,u,i,d,hs,acc,hi,fd,.inl ⟨ino,tl⟩,out⟩,
        doneOutcome hi fk fc out rtv fresh,fa.trans (outcomeAway hi out)⟩,vm⟩⟩
    · apply extendP s2
      obtain ⟨i,d,hi,fd,cert⟩ := createdSelected rt res hs proc made
      obtain ⟨_,_,_,_,_,hi',_,low,_,cl,names,ram⟩ := made.made
      have fk : Frame (OpenKeep p) z.ram u.ram := by rw [ram]; exact madeKeep hs hi' low cl names _
      have fa : Frame (AwayKeep p) z.ram u.ram := by rw [ram]; exact madeAway hs hi' low cl names _
      have fc : Frame ChanKeep z.ram u.ram := by
        rw [ram]; exact (madeFrame hs hi' low cl names _).mono chanTail
      refine relStepP (b := b) handler s2.ready s2.kernel um cert ?_
      rintro l3 c3 v s3 ⟨out,rtv,fresh⟩ vm
      exact ⟨0,.here ⟨s3,v,⟨.inr ⟨y,u,i,d,hs,acc,hi,fd,.inr made,out⟩,
        doneOutcome hi fk fc out rtv fresh,fa.trans (outcomeAway hi out)⟩,vm⟩⟩)
  exact ⟨c1+c2,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Signed
