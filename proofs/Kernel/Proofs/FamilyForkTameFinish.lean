import Kernel.Proofs.FamilyForkTamePlan
import Kernel.Proofs.FamilyForkJournal
import Kernel.Proofs.ProcessRunForkReply

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.SlotModel.ForkTame (mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem raxTame (i : Fin 16) (v : Addr) :
    Avoids Kernel.Proofs.Direct.SlotModel.ForkTame.ForkSet (Write.store (raxCell i) v).journal := by
  have lo := rax_nat i
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp ((⟨j,h⟩ | ⟨j,h⟩ | h) | h | passive)
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp
      omega
    · unfold Window at hp h
      omega
    · have := passive.zone
      unfold Window at hp
      omega

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.SysTransition.result_store
    {x y : View} {i : Fin 16} (h : Testing i x 0x200cd1 y) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 2 y (Unwind (memStore x.ram (raxCell i) x.regs[0])) := by
  apply AvoidCert.atPc h.ip
  slot_avoid_step (mark _ _ ip200cd1 rfl unchanged) with [h.stride,rax_cell,h.value]
  · exact rax_inside i
  · exact raxTame i _
  refine AvoidCert.jump (mark _ _ ip200cd8 rfl unchanged) 0x200ce7 (by decide) (by decide) rfl ?_
  exact .done ⟨rfl,h.sp,h.bx,by simp [h.mem]⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
fork_tame SlotModel.ProcessRun.ForkImageInput.rejected
fork_tame SlotModel.ProcessRun.ForkImageResult.resume
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x : View}

theorem forkRejectTame (hw : valid w) (a : CopySource rs p c x) (bx : rs[3] = stackTF)
    (r15 : rs[15] = Schedule.stride p) (ret : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad x.ram (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (bad : ¬ Direct.UserImage.acceptable (copyRam x.ram) p c) :
    ∃ n, 3 ≤ n ∧ FTrackK w (p ≠ 0) D (journal c) n x (AtForkSchedule rs p c x) := by
  obtain ⟨n,big,copy⟩ := forkTame (D := D) hw a dz
  refine ⟨n+(8+14),by omega,copy.bind ?_⟩
  rintro v ⟨y,⟨arg,eq⟩,post⟩
  have run : memLoad y.ram (fieldAddr p 688) 32 = 1 := by
    rw [eq]
    exact ((call_roles (call_frame x.ram 0x201497)).load
      (role_inside p (by decide) (by decide))).trans ready
  have word : memLoad y.ram 0x123ff48 64 = 0x2070b2 := by
    rw [eq,copyRam,read_past _ _ _ _ _ (by decide)]
    exact ret
  refine (FTrackK.ofAvoid
    (Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.ForkImageInput.rejected
      arg post (by rw [eq]; exact bad))).bind (k := 14) fun z h => ?_
  exact (FTrackK.ofAvoid
    (Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.ForkImageResult.resume
      h arg.pre.diff bx r15 word run)).weaken fun _ q => ⟨y,eq,z,h,q⟩

variable [Kernel.Proofs.NetworkConfig]

theorem rejectTame (he : EnvValid c6iMetalLayout e) (sel : Selected w e p b)
    (dma : FlowCert.DmaBacked b.cpu.external) (a : CopySource rs p c (view b))
    (bx : rs[3] = stackTF) (r15 : rs[15] = Schedule.stride p)
    (ret : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad b.cpu.external (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (mem : restricted w b.cpu.external) (bad : ¬ Direct.UserImage.acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ Resume.PlanCost e sig (CopyTameTick w e sig model p c) n k b (fun l d =>
      Span e sig (CopyTameTick w e sig model p c) k b l d ∧ k+n ≤ l ∧
      restricted w d.cpu.external ∧ Selected w e p d ∧ FlowCert.DmaBacked d.cpu.external ∧
      Kept b d ∧ DataKept b d ∧ SysTransition.AtSchedule (view d) ∧
      ForkLive w rs p c (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  obtain ⟨n,big,track⟩ := forkRejectTame (D := fun _ => False) ready.world a bx r15 ret run dz bad
  have plan := HighCert.ForkTrack.follow (i := k) (sig := sig) track
    (Direct.UserImage.journal_protects ready.world c) (kernelHandler he) ready sel.kernel (.refl _)
    (.refl _) (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun q => pauseAvoid q)
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      exact ⟨⟨chk.1.1.modelReplay cur.1,copyReads chk cur.2⟩,
        chk.1.1.retain cur.1,chk.1.1.root.trans cur.2⟩)
  have rich := carried.map fun _ _ _ _ _ hit =>
    CopyTameTick.ofLog (model := model) ready.world hit.1 hit.2.1 hit.2.2
  refine ⟨n,big,rich.history.weaken ?_⟩
  rintro l d ⟨span,lo,⟨⟨_,back⟩,rd,st,kd,dd,t,⟨y,eq,h⟩,mt,stable⟩,res,_⟩
  have live : ForkLive w rs p c (view b) (view d) := ⟨y,t,eq,h,mt.direct,stable⟩
  exact ⟨span,lo,res,live.selected a.pre.diff sel rd.toReady st kd dd back,rd.aperture,kd,dd,
    live.schedule,live⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
