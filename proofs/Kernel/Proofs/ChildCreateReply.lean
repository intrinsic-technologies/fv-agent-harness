import Kernel.Proofs.ChildCreateBody
import Kernel.Proofs.ChildCreateSchedule
import Kernel.Proofs.ChildCreateApproach
import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.VisitDescriptorDispatch
import Kernel.Proofs.VisitReadFreshEntry
import Kernel.Proofs.FsSyscallPipe2Strong

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open ProcessSwitch (handlerEntry byUser)
open RunGuardCold.Fresh
open SlotModel.VisitDescriptor (routedDesc)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)

private theorem answered {w e sig b j n ip last}
    (original : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (call : IssuedCall w e sig b j 1 n ip)
    (num : (traceWith e sig b j).cpu.GPR[0].toNat = 27)
    (flags : (traceWith e sig b j).cpu.GPR[6].toNat = 0)
    (free : Available (traceWith e sig b j).cpu.external)
    (lt : j < last) (user : (traceWith e sig b last).cpu.CPL = 3) :
    let s := traceWith e sig b
    ∃ t, j + 2 ≤ t ∧ t ≤ last ∧ CoveredPrefix e sig b t ∧
      RepliedW w e sig b j 1 ip t (s t) ∧
      (s t).cpu.GPR[0] ≠ KernelObjects.Dispatch.kBlock ∧ Outcome (s j) (s t) ∧
      (0 ≤ (s t).cpu.GPR[0].toInt → Inheritable (s t) 1 2 ∧ Inheritable (s t) 1 3) := by
  have nr : regRax (traceWith e sig b j).cpu = 27 := BitVec.eq_of_toNat_eq num
  have entry := handlerEntry original
  have src := entry.src
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨cost,plan1⟩ := VisitRead.entryPlan (cost := 183) entry call
    fun o => routedDesc o (.inl nr)
  obtain ⟨l,h,lo,hi,span1,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩ :=
    byUser plan1 (fun s => s.priv) rfl entry.here.covered lt user
  have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
    rw [nr] at hd0
    exact hd0
  have cut := entry.cut span1
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall 1 q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have bootAH : Frame BootPT.area a.cpu.external h.cpu.external :=
    frAH.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e 1 a h x := by
    refine ⟨hw,he,rd,kc,ioH,dmaH,ent.selected.image,bootAH,?_,
      hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    · have wd := hd.word
      rw [sp] at wd
      exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp 1⟩
  have pipeJ (r : Nat) (small : r < 4) :
      ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) =
        ramReadU32 (traceWith e sig b j).cpu.external (Transport.pipeAddr FsRun.lm r) := by
    have area := FsRun.TableBytes.pipe ⟨r,by omega⟩
    exact LoaderSpan.word32 ent.frame _
      (fun t ht => FsRun.Records.input (FsRun.TableBytes.records (area.byte t (by omega))))
  have hU : ∀ r, Pipe2Used e sig b j r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r := by
    intro r hr
    unfold SlotModel.FsRecovery.Close.UsedAt
    rw [pipeJ r.val r.isLt]
    exact hr
  have hU' : ∀ r (small : r < 4), ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) = 1 →
      Pipe2Used e sig b j ⟨r,small⟩ := by
    intro r small hr
    unfold Pipe2Used SlotModel.FsRecovery.Close.UsedAt
    rw [← pipeJ r small]
    exact hr
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp 1⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external := FsRun.TableBytes.channels tabA
  have tabJ : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
  have ptr : x.regs[6] = (traceWith e sig b j).cpu.GPR[7] :=
    (hd.args 0).2.1.trans (fresh.user _ ent.origin.regs).2.1
  have clear : x.regs[2] = 0 :=
    (hd.args 0).2.2.1.trans ((fresh.user _ ent.origin.regs).2.2.1.trans
      (BitVec.eq_of_toNat_eq flags))
  have st : Start w (traceWith e sig b j) h x := ⟨tabJ.trans tabA,ptr,clear,free,rth⟩
  obtain ⟨mb,planb⟩ := body (U := Pipe2Used e sig b j) (b := b)
    (l := l) (sig := sig) st ctx tabA hU
  obtain ⟨t,c,mid,upper,path,atC,d,outcome⟩ := byUser planb
    (fun s => (s.wide.lite hw).2.2.2.priv) atH cut.covered hi user
  have keepAC : Frame (FreshKeepW 1) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external c.cpu.external ∨
      SlotModel.FsRun.Pipe2.Made 1 a.cpu.external c.cpu.external := by
    rcases d.tab with same | made
    · exact .inl (sameAH.trans same)
    · exact .inr (made.back tabA)
  have path2 : Span e sig (Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans path
  have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
  have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
    (pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab nr)
  refine ⟨t,by omega,upper,(path.traced atH cut.covered).1,?_⟩
  rw [atC]
  exact ⟨rp,Pipe2Rax.notBlock d.rax,outcome⟩

theorem pipeOutcome : PipeOutcome := by
  dsimp only [PipeOutcome]
  intro w e sig b j n ip last original call num flags free lt user
  obtain ⟨t,lo,hi,cov,rp,nb,out,_⟩ := answered original call num flags free lt user
  exact ⟨t,lo,hi,cov,rp,nb,out⟩

theorem PipeOutcome.reply (h : PipeOutcome) : PipeReply := by
  dsimp only [PipeReply]
  intro w e sig b j n ip l entry call nr flags free lt user
  obtain ⟨t,lo,hi,cov,rp,nb,result⟩ := h entry call nr flags free lt user
  refine ⟨t,lo,hi,cov,rp,nb,fun ok => ?_⟩
  exact result.resolve_left fun bad => (Int.not_lt.mpr ok) bad.1

theorem pipeReply : PipeReply := pipeOutcome.reply

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView (link User Call Next)
open RunGuardCold (ParkOutside)
open SlotModel.ProcessRun (same_entry)

omit [Kernel.Proofs.NetworkConfig] in
private theorem inheritWord {x y : PlatformState} {f : Fin 32}
    (eq : ramReadU32 y.cpu.external (Transport.fdAddr link 1 f) =
      ramReadU32 x.cpu.external (Transport.fdAddr link 1 f))
    (old : Inheritable x 1 f) : Inheritable y 1 f := by
  have same : FsRecovery.entry y.cpu.external 1 f = FsRecovery.entry x.cpu.external 1 f :=
    (FsRecovery.descriptor_reads _ 1 f).2.trans
      ((congrArg UInt32.toBitVec eq).trans (FsRecovery.descriptor_reads _ 1 f).2.symm)
  unfold Inheritable
  rw [same]
  exact old

private theorem inheritScan (channels : ParkChannels) (f : Fin 32) :
    ScanInvariant 1 (fun x => Inheritable x 1 f) := by
  refine ⟨fun fr old => inheritWord ((FsRun.TableBytes.channels fr).fd 1 f).symm old,?_⟩
  intro w e sig b u ret idle first n flag k x l entry _run old le user
  obtain ⟨j,a,m,r,y,lo,mid,hi,h,out,_⟩ := ProcessSwitch.retryByUser entry le user
  have before : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have same := (FsRun.TableBytes.channels (parkTables before)).trans (channels out)
  exact ⟨j,a,m,r,y,lo,mid,hi,h,out,inheritWord (same.fd 1 f).symm old⟩

private theorem inheritReject (cells : RejectionCells) (f : Fin 32) :
    RejectKeeps 1 (fun x => Inheritable x 1 f) := by
  constructor
  · intro w e sig b i ret k x m l y pick ne _ _ old
    unfold Inheritable
    rw [same_entry (cells.saved pick ne).1 f]
    exact old
  intro w e sig b x i ret l r m g q d tf out ne _ _ old
  unfold Inheritable
  rw [same_entry (cells.trap tf out ne).1 f]
  exact old

theorem inheritedAtIssue {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j l h : Nat}
    (channels : ParkChannels) (cells : RejectionCells)
    (tail : ProcessSwitch.AnswerReturns w e sig b)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b h)
    (stable : BlockFrame.ToolsFrame)
    (le : l ≤ h) (stop : User (traceWith e sig b) h 1)
    (no : ∀ v, l ≤ v → v < h → ¬ Call pin (traceWith e sig b) 1 v)
    (call : Call pin (traceWith e sig b) 1 j) (next : Next (traceWith e sig b) 1 j l)
    (num : (traceWith e sig b j).cpu.GPR[0].toNat = 27)
    (flags : (traceWith e sig b j).cpu.GPR[6].toNat = 0)
    (free : Available (traceWith e sig b j).cpu.external)
    (ok : 0 ≤ (traceWith e sig b l).cpu.GPR[0].toInt) :
    Inheritable (traceWith e sig b h) 1 2 ∧ Inheritable (traceWith e sig b h) 1 3 := by
  have covL := cov.mono le
  have sim := ProcessBoundary.replay (sig := sig) hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (covL.mono next.order) call
  have visit := checkedNext sim covL next
  rw [sim.state (covL.mono (Nat.le_of_lt next.order))] at num flags free
  rw [sim.state covL] at ok
  obtain ⟨t,lo,hi,bd,rp,nb,_,pair⟩ := answered ent issued num flags free visit.order visit.stop.1
  obtain ⟨reg,_,m,d,early,upper,_,ready,files⟩ :=
    saveAnswer tail ent issued visit (sim.covered.mp covL) lo hi bd rp nb
  rw [reg] at ok
  obtain ⟨u,mu,ul,user,silent⟩ := firstAfter (s := traceWith e sig b) upper next.stop.1
  have live := workerLive hb covL next.stop (Nat.le_of_lt next.order) next.start.1
  have none (v : Nat) (uv : u ≤ v) (vh : v < h) : ¬ Call pin (traceWith e sig b) 1 v := by
    by_cases late : l ≤ v
    · exact no v late vh
    exact fun hit => next.away v (by omega) (by omega) ⟨hit.1,hit.2.1⟩
  have move (f : Fin 32) (old : Inheritable (Checked.Execution.traceWith e sig b t) 1 f) :
      Inheritable (traceWith e sig b h) 1 f := by
    have atD : Inheritable d 1 f :=
      inheritWord ((FsRun.SameChannels.of_files files).fd 1 f).symm old
    have atU := approachKeep (inheritScan channels f) (inheritReject cells f)
      (ProcessSwitch.approachAnswer ready) ready.runnable atD mu (covL.mono ul) user silent
      (fun v a c => live v (by omega) (by omega))
    suffices ∀ (fuel a z : Nat), u ≤ a → a ≤ z → z ≤ h → z - a < fuel →
        (traceWith e sig b a).cpu.CPL = 3 → User (traceWith e sig b) z 1 →
        Inheritable (traceWith e sig b a) 1 f → Inheritable (traceWith e sig b z) 1 f from
      this (h+1) u h (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega) user stop atU
    intro fuel
    induction fuel with
    | zero => intros; omega
    | succ fuel ih =>
      intro a z ua az zh len beginAt endAt initial
      rcases Nat.eq_or_lt_of_le az with rfl | lt
      · exact initial
      by_cases middle : ∃ v, a < v ∧ v < z ∧ User (traceWith e sig b) v 1
      · obtain ⟨v,av,vz,seen⟩ := middle
        have mid := ih a v ua (by omega) (by omega) (by omega) beginAt seen initial
        exact ih v z (by omega) (by omega) zh (by omega) seen.1 endAt mid
      have same := stable hb (cov.mono zh) endAt lt beginAt
        (fun v av vz hit => middle ⟨v,av,vz,hit⟩)
        (fun hit => (none a ua (by omega) hit).elim)
      exact inheritWord (same.word f) initial
  exact ⟨move 2 (pair ok).1,move 3 (pair ok).2⟩

end Kernel.Proofs.Direct.ChildCreate
