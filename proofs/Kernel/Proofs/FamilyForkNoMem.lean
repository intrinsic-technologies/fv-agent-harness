import Kernel.Proofs.FamilyForkNoMemFacts
import Kernel.Proofs.ProcessRunLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall
  ForkNM ForkScratch slotNum)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a d : PlatformState}
  {k n k' l cost : Nat} {i c : Fin 16} {ip : Addr} {rs : Regs} {x z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem noMemCopyFrame (h : ForkLive w rs i c x z)
    (bad : ¬ Direct.UserImage.acceptable (copyRam x.ram) i c) :
    ∃ m : Ram, Frame (fun q => Inputs q ∧ ¬ Window 0x123fe50 160 q) x.ram m ∧
      Frame Inputs (memStore m (SysTransition.raxCell i) Direct.UserImage.noMem) z.ram := by
  obtain ⟨y,t,eq,⟨z',⟨y',post,res⟩,_,tram⟩,mt,_⟩ := h
  rcases res with ⟨ok,_,_⟩ | ⟨_,_,ret⟩
  · rw [eq] at ok
    exact (bad ok).elim
  rcases post.result with ⟨ok,_⟩ | ⟨_,_,frs⟩
  · rw [eq] at ok
    exact (bad ok).elim
  refine ⟨z'.ram,?_,?_⟩
  · intro q hq
    rw [ret.ram]
    refine (frs q fun hs => hq.2 ?_).trans ?_
    · unfold Direct.UserImage.scratch Window at hs
      unfold Window
      omega
    · rw [eq]
      exact call_frame _ _ q fun hw => hq.2 (by unfold Window at *; omega)
  · rw [← ret.ax,← tram]
    exact mt.mem

theorem noMemReady (p : Assembly.Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (body : Span e sig (RunGuardCold.ParkTick w e sig b) k' a l d)
    (pos : 0 < cost) (long : k+1+cost ≤ l)
    (fr : Frame (ForkNM i) (traceWith e sig b k).cpu.external d.cpu.external)
    (sel : Selected w e i d) (data : UserAccess.OrdinaryData d.cpu)
    (atS : SysTransition.AtSchedule (view d))
    (words : SysTransition.AnswerWords i (view (traceWith e sig b (k+1)))
      Direct.UserImage.noMem d.cpu.external)
    (fx : FxState.ValidSlot d.cpu.external i) (prior : UserRun.Prior sig l d)
    (mx : FxState.ValidMXCSR d.cpu.MXCSR) (dma : FlowCert.DmaBacked d.cpu.external)
    (descAD : UserRun.TableFrame a d) :
    RunGuardCold.AnswerReady w e sig b (UserResources w) i Direct.UserImage.noMem l d ∧
      SlotModel.NetRun.Denial.PendingKept i (traceWith e sig b k).cpu.external d.cpu.external := by
  have hb := p.boot
  have hw := call.call.landed.world
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  have back : Frame Inputs a.cpu.external (traceWith e sig b k).cpu.external :=
    fun q hq => (ent.frame q hq).symm
  have start := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have ioA := (BootLayout.resourcePidSpan hw start.1 start.2 pre).1
  have present : Direct.HighCert.Backing a.cpu.external d.cpu.external :=
    body.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ h => h)
      fun _ _ _ _ prev edge hit q hq =>
        SlotModel.HighCert.replayPresent edge hit.2.2.2.2.1.log q (prev q hq)
  have layout : Frame SlotModel.DwordCompare.Write.layoutByte a.cpu.external d.cpu.external := by
    intro q hq
    have rg : 0x20d008 ≤ q.toNat ∧ q.toNat < 0x20d1a0 := by
      rcases hq with hw | hw <;>
        first
        | (unfold Window at hw; omega)
        | (unfold Direct.UserMap.layoutArea Window at hw; omega)
    have inp : Inputs q := FsRun.Records.input ⟨by omega,by omega⟩
    refine (fr q ⟨inp,?_,SysTransition.scratch_off (by omega) (by omega) (by omega)⟩).trans
      (back q inp)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have io : SlotModel.DwordCompare.Write.Resources d.cpu.external :=
    ioA.keep layout fun q _ h => present q h
  obtain ⟨common,reg,cond,res,_⟩ := routeFactsPark2 (S := ForkScratch i) hb src chk call pre ent
    body sel fr SysTransition.scratch_tables SysTransition.scratch_resources
    SysTransition.scratch_driver SysTransition.scratch_roles descAD prior mx io dma
  have ticks : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l d :=
    (pre.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
      ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans (body.map fun _ _ _ _ _ hit => hit.1)
  have rolesF : Frame RoleBytes (traceWith e sig b k).cpu.external d.cpu.external :=
    fr.mono fun q hq => ⟨.inl (role_workspace hq),SysTransition.GuardBytes.outside (.inr hq) i,
      SysTransition.scratch_roles q hq⟩
  have keep : memLoad d.cpu.external (fieldAddr i 688) 32 =
      memLoad (traceWith e sig b k).cpu.external (fieldAddr i 688) 32 :=
    rolesF.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))
  refine ⟨⟨⟨k+1,_,cost,p,pos,ticks,long⟩,⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩,atS,
    ⟨_,words⟩,?_,?_,sel,data,cond,common,reg,SysTransition.ForkNM.peers src.peers fr fx,res⟩,
    SysTransition.ForkNM.pending fr⟩
  · rw [SlotModel.Schedule.current,SlotModel.SysTransition.current_load,
      (SysTransition.same_current (SysTransition.ForkNM.guards fr)).trans ent.origin.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact keep.trans ((field_load (traceWith e sig b k) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec ent.origin.runnable))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
