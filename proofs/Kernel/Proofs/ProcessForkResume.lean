import Kernel.Proofs.ProcessForkResult
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter)
open Direct.UserImage (journal reads_frame)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK)
open ProcessFiles (ForkCopyFrom)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {j h k t l : Nat} {b x f a : PlatformState} {ip : Addr} {z : View}

theorem forkResponseTrack (src : ForkCopyFrom w e sig b j p ip h x c k f)
    (reply : ForkReply (view x).regs p c (view f) z) :
    FTrackK w (p ≠ 0) (fun _ => False) (journal c) 14 z
      (fun y => SysTransition.AtSchedule y ∧ y.ram = memStore z.ram (SysTransition.raxCell p) z.regs[0]) := by
  obtain ⟨y,eq,result⟩ := reply
  have run : memLoad y.ram (fieldAddr p 688) 32 = 1 := by
    rw [eq]
    exact ((call_roles (call_frame (view f).ram 0x201497)).load
      (role_inside p (by decide) (by decide))).trans src.resources.run
  have word : memLoad y.ram 0x123ff48 64 = 0x2070b2 := by
    rw [eq,copyRam,read_past _ _ _ _ _ (by decide)]
    exact src.resources.ret
  exact FTrackK.ofAvoid (ForkTame.Checked.SlotModel.ProcessRun.ForkImageResult.resume
    result src.diff src.entry.2.entry.bx src.entry.2.entry.r15 word run)

theorem forkResponse (he : EnvValid c6iMetalLayout e)
    (src : ForkCopyFrom w e sig b j p ip h x c k f)
    (span : Span e sig (SuccessTameTick w e sig b p c (pidCounter f)) k f t a)
    (mem : restricted w a.cpu.external) (kept : Kept f a) (data : DataKept f a)
    (point : ForkPoint w e z a) (post : ForkReply (view x).regs p c (view f) z)
    (actual : traceWith e sig b t = a) (cov : CoveredPrefix e sig b t)
    (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, Span e sig (CopyTameTick w e sig b p c) t a m d ∧ t < m ∧ m ≤ l ∧
      restricted w d.cpu.external ∧ Selected w e p d ∧ FlowCert.DmaBacked d.cpu.external ∧
      Kept f d ∧ DataKept f d ∧ ForkLive w (view x).regs p c (view f) (view d) ∧
      Frame (UserState.Reads p) a.cpu.external d.cpu.external ∧
      (StageReply (view x).regs p c (view f) z → ChosenStages w (view x).regs p c (view f) (view d)) := by
  have hw := point.ready.world
  have plan := HighCert.ForkTrack.follow (i := t) (sig := sig) (forkResponseTrack src post)
    (Direct.UserImage.journal_protects hw c) (kernelHandler he) point.ready point.state point.same
    point.stable Direct.HighCert.Policy.none trivial (fun q => pauseAvoid q)
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
    plan ⟨mem,kept.root.trans src.selected.root⟩ (by
      intro u a d o _ chk cur
      exact ⟨⟨chk.1.1.modelReplay cur.1,copyReads chk cur.2⟩,
        chk.1.1.retain cur.1,chk.1.1.root.trans cur.2⟩)
  have rich := carried.map fun _ _ _ _ _ hit =>
    CopyTameTick.ofLog (model := b) hw hit.1 hit.2.1 hit.2.2
  obtain ⟨m,d,tail,bound,⟨_,lo,⟨_,rd,st,kd,dd,s,⟨stop,ram⟩,mt,stable⟩,res,_⟩⟩ :=
    KeyHandoff.before_user rich.history.toPrefix actual cov (fun hit => hit.1.1.1.priv.1) le user
  have back := (successFrames (span.trans (tail.map fun _ _ _ _ _ hit => hit.chosen hw _))).1
  obtain ⟨y,eq,result⟩ := post
  have live : ForkLive w (view x).regs p c (view f) (view d) :=
    ⟨y,s,eq,⟨z,result,stop,ram⟩,mt.direct,stable⟩
  have sel := live.selected src.diff src.selected rd.toReady st (kept.trans kd) (data.trans dd) back
  refine ⟨m,d,tail,by omega,bound,res,sel,rd.aperture,kept.trans kd,data.trans dd,live,?_,?_⟩
  · have store : Frame (UserState.Reads p) z.ram s.ram := by
      rw [ram]
      exact result_reads p p _ _
    exact fun q hq => ((reads_frame hw stable p q hq).trans (store q hq)).trans
      (reads_frame hw point.stable p q hq).symm
  · rintro ⟨arg,v,child,root,bp,copy,image,stages,keep⟩
    exact ⟨arg,v,child,root,bp,z,s,copy,image,stages,keep src.selected.ready.present,stop,ram,
      mt.direct,stable⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
