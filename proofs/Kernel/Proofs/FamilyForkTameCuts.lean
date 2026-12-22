import Kernel.Proofs.FamilyForkTameIncrement

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def stateWord (c : Fin 16) := Window (0x20d210 + 912 * c.val + 688) 4

def PPublish (c : Fin 16) (q : Addr) := ForkSet q ∧ ¬ stateWord c q

def KPublish (c : Fin 16) (q : Addr) := HighCert.ForkKT q ∧ ¬ stateWord c q

theorem stateStore (c : Fin 16) : Avoids (PPublish c) (Write.store (fieldAddr c 688) 1#32).journal := by
  have hf := field_nat c (off := 688) (by decide)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro q hq h
    exact h.2 (by unfold stateWord; rw [hf] at hq; exact hq)

theorem KPublish.split {c : Fin 16} {p : Addr} (h : KPublish c p) :
    PPublish c p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p := by
  obtain ⟨hk,hn⟩ := h
  rcases hk with hp | mac | flag
  · exact .inl ⟨hp,hn⟩
  · exact .inr (.inl mac)
  · exact .inr (.inr flag)

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem AtPublish.store {c : Fin 16} {pid : BitVec 32} {Q : View → Prop} {x : View}
    (h : AtPublish c pid Q x) :
    AvoidCert (ForkTame.PPublish c) Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped
      1 x (fun y => y = publishedView c x) := by
  have state : forkOff c.val + 0x20d4c0#64 = fieldAddr c 688 := ProcRecovery.fork_field c 688
  apply AvoidCert.atPc h.pc
  tame_step ip2015b7 with [h.idx,state]
  · exact proc_write c (off := 688) (n := 4) (by decide)
  · exact ForkTame.stateStore c
  exact .done rfl

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal acceptable)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x z : View}

def ForkReply (rs : Regs) (p c : Fin 16) (x z : View) : Prop :=
  ∃ y : View, y.ram = copyRam x.ram ∧ ForkImageResult rs p c y z

theorem copyPresent {n : Nat} {Q : View → Prop} (track : FTrackK w (p ≠ 0) D (journal c) n x Q) :
    FTrackK w (p ≠ 0) D (journal c) n x (fun v => Q v ∧ (Direct.Present x.ram → Direct.Present v.ram)) := by
  induction track with
  | done post => exact .done ⟨post,id⟩
  | @issue _ u _ _ op site skip mx ip guard safe _ ih =>
    refine HighCert.ForkTrack.issue site skip mx ip guard safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval u sample).write.present pr)⟩
  | @memory _ u _ _ op site pub priv skip mx ip guard log safe _ ih =>
    refine HighCert.ForkTrack.memory site pub priv skip mx ip guard log safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval u sample).write.present pr)⟩

def StageReply (rs : Regs) (p c : Fin 16) (x t : View) : Prop :=
  ∃ (y v a u : View) (bp : Addr), y.ram = copyRam x.ram ∧ Direct.UserImage.Post p c y v ∧
    ForkStages rs p c v a u bp t ∧ (Direct.Present x.ram → Direct.Present u.ram)

theorem StageReply.reply (h : StageReply rs p c x z) (ok : acceptable (copyRam x.ram) p c) :
    ForkReply rs p c x z := by
  obtain ⟨y,v,a,u,bp,eq,post,stages,_⟩ := h
  rw [← eq] at ok
  have good : v.regs[0] = 0 := post.result.elim (fun f => f.2.1) (fun f => (f.1 ok).elim)
  exact ⟨y,eq,v,post,.inl ⟨ok,good,a,u,bp,stages⟩⟩

theorem toIncrementStages (hw : valid w) (a : CopySource rs p c x) (dz : c ≠ 0)
    (ok : acceptable (copyRam x.ram) p c) :
    ∃ n, 3 ≤ n ∧ FTrackK w (p ≠ 0) D (journal c) n x
      (AtIncrement c (memLoad x.ram 0x20d1f4 32) (childCost (copyRam x.ram) p) (StageReply rs p c x)) := by
  obtain ⟨n,big,copy⟩ := forkTame (D := D) hw a dz
  refine ⟨n+2690,by omega,(copyPresent copy).bind ?_⟩
  rintro v ⟨⟨y,⟨arg,eq⟩,post⟩,back⟩
  have cut := arg.beforeIncrementStages post (by rw [eq]; exact ok)
  have same : memLoad y.ram 0x20d1f4 32 = memLoad x.ram 0x20d1f4 32 := by
    rw [eq,copyRam,read_past _ _ _ _ _ (by decide)]
  rw [same,eq] at cut
  apply FTrackK.ofAvoid
  apply cut.weaken
  intro _ inc
  apply inc.weaken
  rintro _ ⟨child,root,bp,stages,keep⟩
  exact ⟨y,v,child,root,bp,eq,post,stages,fun pr => keep (back pr)⟩

def AfterAnswer (p : Fin 16) (Q : View → Prop) (s : View) : Prop :=
  ∃ t : View, Q t ∧ SysTransition.AtSchedule s ∧ s.ram = memStore t.ram (SysTransition.raxCell p) t.regs[0]

theorem afterPublishWith {pid : BitVec 32} {Q : View → Prop} (h : AtPublish c pid Q z)
    (reply : ∀ t, Q t → ForkReply rs p c x t)
    (diff : p ≠ c) (bx : rs[3] = stackTF) (r15 : rs[15] = Schedule.stride p)
    (ret : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad x.ram (fieldAddr p 688) 32 = 1) :
    FTrackK w (p ≠ 0) D (journal c) 21 (publishedView c z) (AfterAnswer p Q) := by
  apply FTrackK.ofAvoid
  apply Direct.LoaderBoundary.AvoidCert.bind (k := 14) h.afterStore
  intro t post
  obtain ⟨y,eq,result⟩ := reply t post
  have run : memLoad y.ram (fieldAddr p 688) 32 = 1 := by
    rw [eq]
    exact ((call_roles (call_frame x.ram 0x201497)).load
      (role_inside p (by decide) (by decide))).trans ready
  have word : memLoad y.ram 0x123ff48 64 = 0x2070b2 := by
    rw [eq,copyRam,read_past _ _ _ _ _ (by decide)]
    exact ret
  exact (ForkTame.Checked.SlotModel.ProcessRun.ForkImageResult.resume result diff bx r15 word run).weaken
    fun _ q => ⟨t,post,q⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
