import Kernel.Proofs.NicAdminChdirBodyGrant
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.SysCallFcntlStages
import Kernel.Proofs.RunGuardFreshEndAt
import Kernel.Proofs.SlotModelHistoryRule
import Kernel.Proofs.NicAdminGetcwdSegEnd
import Kernel.Proofs.FamilyPathsMkdirPlan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr field_nat field_workspace)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf EndAt EndAtCwd SegEnd toEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirCallRam)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem chdirCallFrame (rs : Regs) (m : Ram) :
    Frame (fun p => ¬ Window 0x1220000 0x1ff18 p) m (chdirCallRam rs m) := by
  unfold chdirCallRam
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_)
    (by decide) ?_
  all_goals
    intro q hq lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window at hq
    omega

theorem chdirCallRam_call (rs : Regs) (m : Ram) :
    memLoad (chdirCallRam rs m) 0x123fef8 64 = 0x204d4a := by
  unfold chdirCallRam
  exact read_back _ _ _ (by decide) (by decide)

theorem chdirCallRam_bx (rs : Regs) (m : Ram) :
    memLoad (chdirCallRam rs m) 0x123ff08 64 = rs[3] := by
  unfold chdirCallRam
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
  all_goals first
    | exact read_back _ _ _ (by decide) (by decide)
    | (unfold Separate; simp only [BitVec.reduceToNat]; omega)
    | decide

theorem chdirCallRam_rbp (rs : Regs) (m : Ram) :
    memLoad (chdirCallRam rs m) 0x123ff10 64 = rs[5] := by
  unfold chdirCallRam
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
  all_goals first
    | exact read_back _ _ _ (by decide) (by decide)
    | (unfold Separate; simp only [BitVec.reduceToNat]; omega)
    | decide

theorem chdirCallRam_ret (rs : Regs) (m : Ram) :
    memLoad (chdirCallRam rs m) 0x123ff18 64 = memLoad m 0x123ff18 64 := by
  unfold chdirCallRam
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,
    read_past _ _ _ _ _ ?_]
  all_goals first
    | (unfold Separate; simp only [BitVec.reduceToNat]; omega)
    | decide

theorem chdirOutside {rs : Regs} {m : Ram} {y x : View} (cl : ChdirCall rs m y) (mt : Matches y x)
    {p : Addr} (lo : ¬ Window 0x123fe40 200 p) (hi : ¬ Window 0x629300 0x280 p) :
    Resolve.outside x 0x123fe40 p := by
  unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
  rw [mt.regs,cl.path,cl.name,cl.dir,cl.ino]
  unfold Window at lo hi ⊢
  simp only [BitVec.reduceToNat]
  omega

theorem chdirFrameHY {rs : Regs} {m : Ram} {y1 x1 z : View} (cl : ChdirCall rs m y1)
    (mt : Matches y1 x1) (post : Resolve.Post x1 0x123fe40 0x204d4a z) :
    Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram := by
  have f1 : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m y1.ram := by
    rw [cl.mem]
    exact (chdirCallFrame rs m).mono fun p hp hw => hp.2 (Or.inl hw)
  have f2 : Frame (fun p => Inputs p ∧ ¬ pathScratch p) y1.ram x1.ram :=
    mt.mem.mono fun _ hp => hp.1
  have f3 : Frame (fun p => Inputs p ∧ ¬ pathScratch p) x1.ram z.ram :=
    post.frame.mono fun p hp => chdirOutside cl mt
      (fun hw => hp.2 (Or.inl (by unfold Window at hw ⊢; omega)))
      (fun hw => hp.2 (Or.inr hw))
  exact (f1.trans f2).trans f3

theorem chdirBackOf {rs : Regs} {m : Ram} {y1 x1 z : View} (cl : ChdirCall rs m y1)
    (mt : Matches y1 x1) (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (post : Resolve.Post x1 0x123fe40 0x204d4a z) : ChdirBack rs z := by
  have word (q : Addr) (lo : 0x123ff08 ≤ q.toNat) (hi : q.toNat + 8 ≤ 0x123ff20) :
      memLoad z.ram q 64 = memLoad (chdirCallRam rs m) q 64 := by
    have e1 : memLoad z.ram q 64 = memLoad x1.ram q 64 :=
      post.frame.load ⟨by omega,by omega,fun p l u => chdirOutside cl mt
        (by unfold Window; omega) (by unfold Window; omega)⟩
    have e2 : memLoad x1.ram q 64 = memLoad y1.ram q 64 :=
      mt.mem.load ⟨by omega,by omega,fun p l u => Workspace.input (.inr (.inl ⟨by omega,by omega⟩))⟩
    rw [e1,e2,cl.mem]
  refine ⟨post.pc,post.sp.trans (by decide),post.bp.trans (by rw [mt.regs]; exact cl.bp),
    ?_,?_,?_⟩
  · exact (word 0x123ff08 (by decide) (by decide)).trans (chdirCallRam_bx rs m)
  · exact (word 0x123ff10 (by decide) (by decide)).trans (chdirCallRam_rbp rs m)
  · exact ((word 0x123ff18 (by decide) (by decide)).trans (chdirCallRam_ret rs m)).trans ret

theorem chdirCwdInside (i : Fin 16) :
    Inside (fun p => Inputs p ∧ ¬ pathScratch p) (fieldAddr i 724) 4 := by
  have rd724 := field_workspace i (off := 724) (n := 4) (by decide)
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  refine ⟨rd724.1,rd724.2.1,fun q lo hi => ⟨(Or.inl (rd724.2.2 q lo hi) : Inputs q),?_⟩⟩
  unfold pathScratch Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem chdirEntryTables {nr : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (rd : SlotModel.Ready w e h) :
    FsRun.RuntimeTables w h.cpu.external := by
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  exact rt.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
    fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
