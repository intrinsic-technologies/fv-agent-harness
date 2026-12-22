import Kernel.Proofs.ProcessFilesOpenEffectCreate
import Kernel.Proofs.ProcessFilesOpenEffectExisting
import Kernel.Proofs.ProcessFilesTail

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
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

open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)

theorem selectedCreation (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (made : Creation p i y u) :
    ∃ d : Fin 32, y.regs[2] = BitVec.ofNat 64 d.val ∧
      NetRun.DenialVisit.LeafCert ReleaseAll (Open.Mode.total u i) u (fun v =>
        Open.Mode.Outcome rs u poolWords i p d v ∧ RuntimeTables w v.ram ∧
          KernelObjects.FdPipe.slotNumber u.ram p d = 0) := by
  obtain ⟨d0,m',yc,n,hd,_,_,args,free,low,cl,names,_,ram⟩ := made.allocation
  have pos := made.positive
  have hi := made.bound
  have par : (memLoad m' 0x123fe94 32).toNat < 256 := by
    rw [args.parent,BitVec.toNat_ofNat]
    omega
  have t := made.tail
  obtain ⟨d,fdv,slot⟩ := fdSlot h
  have bounds := inodeAddr_bounds hi
  have fM : Frame Records z.ram m' := by
    refine ((splitStores h).mono ?_).trans (low.mono ?_)
    · intro q hq hit
      unfold Records at hq
      unfold Window at hit
      omega
    · intro q hq hit
      unfold Records at hq
      unfold Window at hit
      omega
  have rtM : RuntimeTables w m' := rt.frame fM
  have lo4 : 4 ≤ i := Direct.FsRun.WorkDir.fresh rtM.dir rtM.boot.key (by omega) free
  obtain ⟨rtN,_⟩ := cl.tables rtM (by omega) hi free par names
  have fr : Frame TailKeep z.ram u.ram := by rw [ram]; exact madeFrame h hi low cl names _
  have rtU : RuntimeTables w u.ram := by
    rw [ram]
    refine rtN.frame (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
    intro q hq lo hi'
    unfold Records at hq
    simp only [BitVec.reduceToNat] at lo hi'
    omega
  refine ⟨d,fdv,tailCert rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc)) ?_
    (by rw [t.fd,fdv]) (res.saved.frame (fr.mono fun _ hq => by unfold TailKeep; exact .inr hq))
    (slotZero (by rw [slotKept fr]; exact slot)) (fun _ _ => by omega) (fun _ => lo4)⟩
  rw [ram]
  refine (read_back n 0x123fee4#64 ((bump i).setWidth 32) (by decide) (by decide)).trans ?_
  apply BitVec.eq_of_toNat_eq
  simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

def Branch (p : Fin 16) (y u : View) : Prop :=
  (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ Existing p i y u) ∨
    (memLoad y.ram 0x123fee4 32 = 0xffffffff ∧ ∃ i, Creation p i y u)

variable [Kernel.Proofs.NetworkConfig]

theorem splitPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (res : OpenResolved rs m z) (h : AtSplit rs p z y)
    (proc : rs[7] = Direct.ProcessRun.entryAddr p) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.HeadExit rs z u ∨ Branch p y u) ∧ Matches u (view c)) := by
  have ok := res.success h.ok
  have dirW : memLoad y.ram 0x123fee0 32 = memLoad z.ram 0x123fee0 32 := by
    rw [h.ram]
    simp (disch := first | decide | (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [read_past]
  have inoW : memLoad y.ram 0x123fee4 32 = memLoad z.ram 0x123fee4 32 := by
    rw [h.ram]
    simp (disch := first | decide | (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [read_past]
  have procE : y.regs[14] = Direct.ProcessRun.entryAddr p := h.caller.trans proc
  have pc := h.pc
  rw [← h.ram] at pc
  by_cases ab : (memLoad y.ram 0x123fee4 32).setWidth 64 = 0xffffffff
  · rw [ite_eq_left ab] at pc
    have missing : memLoad y.ram 0x123fee4 32 = 0xffffffff := by bv_kernel
    obtain ⟨cost,pl⟩ := absentPlanP (b := b) (k := k) handler hrd kc hm mt pc
      (d := (memLoad y.ram 0x123fee0 32).toNat) (by rw [dirW]; exact ok.1) h.sp h.bp
      (word_ofNat _) procE
    obtain ⟨m',total⟩ := RunGuardCold.Cost.bindVariable pl
      (S := fun l c => SegEnd w e sig b k a l c ∧ ∃ u, (Signed.HeadExit rs z u ∨
        Branch p y u) ∧ Matches u (view c)) (by
      rintro l c ⟨s,_,u,out,um⟩
      rcases out with lx | made
      · apply extendP s
        refine relStepP (b := b) handler s.ready s.kernel um
          (Signed.splitExit res h lx.pc lx.sp lx.value lx.ram) ?_
        rintro l' c' t s' ex tm
        exact ⟨0,.here ⟨s',t,.inl ex,tm⟩⟩
      · exact ⟨0,.here ⟨s,u,.inr (.inr ⟨missing,made⟩),um⟩⟩)
    exact ⟨cost+m',total⟩
  · rw [ite_eq_right ab] at pc
    have hi : (memLoad y.ram 0x123fee4 32).toNat < 256 := by
      rcases ok.2 with lt | none
      · rw [inoW]; exact lt
      · rw [inoW,none] at ab
        exact absurd (by decide) ab
    have cx : y.regs[1] = (BitVec.ofNat 32 (memLoad y.ram 0x123fee4 32).toNat).setWidth 64 := by
      rw [h.idx,← word_ofNat]
    obtain ⟨cost,pl⟩ := existsPlanP (b := b) (k := k) handler hrd.toReady kc mt hi pc cx procE
      h.sp h.bp
    obtain ⟨m',total⟩ := RunGuardCold.Cost.bindVariable pl
      (S := fun l c => SegEnd w e sig b k a l c ∧ ∃ u, (Signed.HeadExit rs z u ∨
        Branch p y u) ∧ Matches u (view c)) (by
      rintro l c ⟨s,u,out,um⟩
      rcases out with ex | tail
      · apply extendP s
        refine relStepP (b := b) handler s.ready s.kernel um
          (Signed.splitExit res h ex.pc ex.sp ex.value (by rw [ex.ram]; exact Frame.refl _)) ?_
        rintro l' c' t s' hx tm
        exact ⟨0,.here ⟨s',t,.inl hx,tm⟩⟩
      · exact ⟨0,.here ⟨s,u,.inr (.inl ⟨_,hi,word_ofNat _,tail⟩),um⟩⟩)
    exact ⟨cost+m',total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
